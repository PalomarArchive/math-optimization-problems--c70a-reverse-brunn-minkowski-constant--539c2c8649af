module

public import ReverseBrunnMinkowskiLB.TransferCert
public import ReverseBrunnMinkowskiLB.ComponentSoundness
public import ReverseBrunnMinkowskiLB.ComponentTheorem
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum


open scoped BigOperators
open Real Finset Set

public section

namespace ReverseBrunnMinkowskiLB

theorem qMinInt_le_real {sLo sHi kin kout : Int} {s : ℝ}
    (hkin : 0 ≤ kin) (hkout : 0 ≤ kout)
    (hlo : (sLo : ℝ) / 10000 ≤ s) (hhi : s ≤ (sHi : ℝ) / 10000) :
    (qMinInt sLo sHi kin kout : ℝ) / (10000000000 : ℝ) ≤
      if s ≤ 1 then ((kout : ℝ) / 1000000) * (1 - s)
      else ((kin : ℝ) / 1000000) * (s - 1) := by
  have hkin_r : (0 : ℝ) ≤ (kin : ℝ) := by exact_mod_cast hkin
  have hkout_r : (0 : ℝ) ≤ (kout : ℝ) := by exact_mod_cast hkout
  have h10k : (0 : ℝ) < 10000 := by norm_num
  have h10b : (0 : ℝ) < 10000000000 := by norm_num
  have hcs : cScale = 10000 := rfl
  unfold qMinInt
  by_cases hcross : (isNN (cScale - sLo) && isNN (sHi - cScale)) = true
  · simp only [hcross, ↓reduceIte, Int.cast_zero, zero_div]
    split_ifs with hs
    · exact mul_nonneg (div_nonneg hkout_r (by norm_num)) (sub_nonneg.mpr hs)
    · exact mul_nonneg (div_nonneg hkin_r (by norm_num)) (sub_nonneg.mpr (le_of_not_ge hs))
  · simp only [hcross]
    have hnot : ¬(sLo ≤ cScale ∧ cScale ≤ sHi) := by
      intro ⟨h1, h2⟩
      apply hcross
      simp only [Bool.and_eq_true, isNN_iff]
      exact ⟨by omega, by omega⟩
    have hmin_le : ∀ a b : Int, (intMin a b : ℝ) ≤ (a : ℝ) ∧ (intMin a b : ℝ) ≤ (b : ℝ) :=
      fun a b => ⟨by exact_mod_cast intMin_le_left a b, by exact_mod_cast intMin_le_right a b⟩
    by_cases h1 : cScale - sLo ≥ 0
    · have h2 : sHi < cScale := by omega
      have h1_b : isNN (cScale - sLo) = true := (isNN_iff _).mpr (by omega)
      have h2_b : isNN (cScale - sHi) = true := (isNN_iff _).mpr (by omega)
      simp only [h1_b, h2_b, ↓reduceIte]
      have hs_lt : s < 1 := by
        have : (sHi : ℝ) < 10000 := by exact_mod_cast (by omega : sHi < 10000)
        linarith
      simp only [hs_lt.le, ↓reduceIte]
      have hle2 := (hmin_le (kout * (cScale - sLo)) (kout * (cScale - sHi))).2
      have hreal : ((kout * (cScale - sHi) : Int) : ℝ) / 10000000000 =
          ((kout : ℝ) / 1000000) * (1 - (sHi : ℝ) / 10000) := by
        push_cast [hcs]; ring
      calc (intMin (kout * (cScale - sLo)) (kout * (cScale - sHi)) : ℝ) / 10000000000
          ≤ ((kout * (cScale - sHi) : Int) : ℝ) / 10000000000 :=
            div_le_div_of_nonneg_right hle2 h10b.le
        _ = ((kout : ℝ) / 1000000) * (1 - (sHi : ℝ) / 10000) := hreal
        _ ≤ ((kout : ℝ) / 1000000) * (1 - s) := by gcongr
    · have h1_f : isNN (cScale - sLo) = false := by
        rw [Bool.eq_false_iff]; intro ht; exact h1 (by have := (isNN_iff _).mp ht; omega)
      have hle_lohi : sLo ≤ sHi := by
        have : (sLo : ℝ) ≤ (sHi : ℝ) := by linarith
        exact_mod_cast this
      have h2_f : isNN (cScale - sHi) = false := by
        rw [Bool.eq_false_iff]; intro ht; exact h1 (by have := (isNN_iff _).mp ht; omega)
      simp only [h1_f, h2_f, Bool.false_eq_true, ↓reduceIte]
      have hs_gt : 1 < s := by
        have : (10000 : ℝ) < (sLo : ℝ) := by exact_mod_cast (by omega : 10000 < sLo)
        linarith
      simp only [not_le.mpr hs_gt, ↓reduceIte]
      have hle1 := (hmin_le (kin * (sLo - cScale)) (kin * (sHi - cScale))).1
      have hreal : ((kin * (sLo - cScale) : Int) : ℝ) / 10000000000 =
          ((kin : ℝ) / 1000000) * ((sLo : ℝ) / 10000 - 1) := by
        push_cast [hcs]; ring
      calc (intMin (kin * (sLo - cScale)) (kin * (sHi - cScale)) : ℝ) / 10000000000
          ≤ ((kin * (sLo - cScale) : Int) : ℝ) / 10000000000 :=
            div_le_div_of_nonneg_right hle1 h10b.le
        _ = ((kin : ℝ) / 1000000) * ((sLo : ℝ) / 10000 - 1) := hreal
        _ ≤ ((kin : ℝ) / 1000000) * (s - 1) := by gcongr

theorem node_m0_sound {a : Int × Int × Bool × Int × Int × Int}
    (ha : a ∈ binRecs) {c q : ℝ}
    (hlo : (a.1 : ℝ) / 10000 ≤ c) (hhi : c ≤ (a.2.1 : ℝ) / 10000)
    (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 c)
    (hq : (let kin := if a.2.2.1 then kinM else kinO
           let kout := if a.2.2.1 then koutM else koutO
           if c ≤ 1 then ((kout : ℝ) / 1000000) * (1 - c)
           else ((kin : ℝ) / 1000000) * (c - 1)) ≤ q) :
    0 ≤ phi0 c - (muInt : ℝ) / 1000000 + q := by
  have hok : isNN ((a.2.2.2.1 - muInt) * cScale +
      qMinInt a.1 a.2.1 (if a.2.2.1 then kinM else kinO) (if a.2.2.1 then koutM else koutO)) = true :=
    List.all_eq_true.mp cert_m0_ok a ha
  have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale +
      qMinInt a.1 a.2.1 (if a.2.2.1 then kinM else kinO) (if a.2.2.1 then koutM else koutO) : Int) : ℝ) :=
    by exact_mod_cast (isNN_iff _).mp hok
  have hkin : 0 ≤ (if a.2.2.1 then kinM else kinO) := by
    split_ifs <;> norm_num [kinM, kinO]
  have hkout : 0 ≤ (if a.2.2.1 then koutM else koutO) := by
    split_ifs <;> norm_num [koutM, koutO]
  have hqm := qMinInt_le_real hkin hkout hlo hhi
  have hdiv : (0 : ℝ) ≤ ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
      (qMinInt a.1 a.2.1 (if a.2.2.1 then kinM else kinO) (if a.2.2.1 then koutM else koutO) : ℝ) / 10000000000 := by
    have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
    have h1 := div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 10000000000)
    push_cast at h1; rw [hcs] at h1; linarith
  linarith

theorem node_m1_sound {a b : Int × Int × Bool × Int × Int × Int}
    (ha : a ∈ binRecs) (hb : b ∈ binRecs) {c cj q : ℝ}
    (hlo : (a.1 : ℝ) / 10000 ≤ c) (hhi : c ≤ (a.2.1 : ℝ) / 10000)
    (hloj : (b.1 : ℝ) / 10000 ≤ cj) (hhij : cj ≤ (b.2.1 : ℝ) / 10000)
    (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 c)
    (hri : 0 ≤ (a.2.2.2.2.1 : ℝ)) (hrj : 0 ≤ (b.2.2.2.2.1 : ℝ))
    (hlrj : (b.2.2.2.2.2 : ℝ) = (b.1 : ℝ) * (b.2.2.2.2.1 : ℝ))
    (hq : (let kin := if a.2.2.1 && b.2.2.1 then kinM else kinO
           let kout := if a.2.2.1 then koutM else koutO
           if c + cj ≤ 1 then ((kout : ℝ) / 1000000) * (1 - (c + cj))
           else ((kin : ℝ) / 1000000) * ((c + cj) - 1)) ≤ q) :
    0 ≤ phi0 c - (muInt : ℝ) / 1000000 + q +
        cj * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
  have hokA := List.all_eq_true.mp cert_m1_ok a ha
  have hok := List.all_eq_true.mp hokA b hb
  have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale +
      qMinInt (a.1 + b.1) (a.2.1 + b.2.1) (if a.2.2.1 && b.2.2.1 then kinM else kinO)
        (if a.2.2.1 then koutM else koutO) +
      b.2.2.2.2.2 - a.2.2.2.2.1 * b.2.1 : Int) : ℝ) :=
    by exact_mod_cast (isNN_iff _).mp hok
  have hkin : 0 ≤ (if a.2.2.1 && b.2.2.1 then kinM else kinO) := by
    split_ifs <;> norm_num [kinM, kinO]
  have hkout : 0 ≤ (if a.2.2.1 then koutM else koutO) := by
    split_ifs <;> norm_num [koutM, koutO]
  have hsLo : ((a.1 + b.1 : Int) : ℝ) / 10000 ≤ c + cj := by push_cast; linarith
  have hsHi : c + cj ≤ ((a.2.1 + b.2.1 : Int) : ℝ) / 10000 := by push_cast; linarith
  have hqm := qMinInt_le_real hkin hkout hsLo hsHi
  have hdiv : (0 : ℝ) ≤ ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
      (qMinInt (a.1 + b.1) (a.2.1 + b.2.1) (if a.2.2.1 && b.2.2.1 then kinM else kinO)
        (if a.2.2.1 then koutM else koutO) : ℝ) / 10000000000 +
      ((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) -
      ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000) := by
    have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
    have h1 := div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 10000000000)
    push_cast at h1; rw [hcs, hlrj] at h1; linarith
  have h1 : ((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) ≤
      cj * ((b.2.2.2.2.1 : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_right hloj (div_nonneg hrj (by norm_num))
  have h2 : cj * ((a.2.2.2.2.1 : ℝ) / 1000000) ≤
      ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_right hhij (div_nonneg hri (by norm_num))
  linarith

theorem node_m5_sound {c μ kin cap : ℝ} {m : ℕ} (hm : 5 ≤ m)
    {sOther rSum rSelf : ℝ}
    (hphi : 0 ≤ phi0 c) (hc : (289 : ℝ) / 1000 ≤ c)
    (hkin : (57500 : ℝ) / 1000000 ≤ kin) (hcap : rSelf ≤ cap)
    (hcap_eq : cap = (26000 : ℝ) / 1000000) (hmu_eq : μ = (394 : ℝ) / 100000)
    (hsO : (m : ℝ) * ((289 : ℝ) / 1000) ≤ sOther)
    (hrS_nn : 0 ≤ rSum) :
    0 ≤ phi0 c - μ + kin * (c + sOther - 1) + (rSum - rSelf * sOther) := by
  have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcap_nn : 0 ≤ cap := by rw [hcap_eq]; norm_num
  have hcoef : 0 ≤ kin - cap := by linarith
  have hsO_ge : (5 : ℝ) * (289 / 1000) ≤ sOther := by nlinarith
  have hstep1 : (kin - cap) * sOther + kin * (c - 1) ≤ kin * (c + sOther - 1) - rSelf * sOther := by
    have : rSelf * sOther ≤ cap * sOther := mul_le_mul_of_nonneg_right hcap (by linarith)
    linarith
  have hstep2 : (kin - cap) * (5 * (289 / 1000)) + kin * ((289 / 1000) - 1) ≤
      (kin - cap) * sOther + kin * (c - 1) := by
    have ha : (kin - cap) * (5 * (289 / 1000)) ≤ (kin - cap) * sOther :=
      mul_le_mul_of_nonneg_left hsO_ge hcoef
    have hb : kin * ((289 / 1000) - 1) ≤ kin * (c - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hnum : (0 : ℝ) ≤ -μ + (kin - cap) * (5 * (289 / 1000)) + kin * ((289 / 1000) - 1) := by
    rw [hmu_eq, hcap_eq]; nlinarith
  linarith

end ReverseBrunnMinkowskiLB
