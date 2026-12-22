module

public import ReverseBrunnMinkowskiLB.TransferCertM2ChecksA
public import ReverseBrunnMinkowskiLB.TransferCertM2ChecksB
public import ReverseBrunnMinkowskiLB.TransferCertEndpointChecksA
public import ReverseBrunnMinkowskiLB.TransferCertEndpointChecksB
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity


open scoped BigOperators
open Real Finset Set

public section

namespace ReverseBrunnMinkowskiLB

theorem checkM2BelowLoop_sound {base kout rA rem : Int} {cs : List BinRec}
    (h : checkM2BelowLoop base kout rA rem cs = true)
    {c : BinRec} (hc : c ∈ cs) (hrem : c.2.1 ≤ rem) :
    0 ≤ base + (c.2.2.2.2.2 - rA * c.2.1 - kout * c.2.1) := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    simp only [checkM2BelowLoop, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hmem
    · have hnn : isNN (rem - c.2.1) = true := (isNN_iff _).mpr (by omega)
      simp only [hnn, ↓reduceIte] at h
      exact (isNN_iff _).mp h.1
    · exact ih h.2 hmem

theorem checkM2AboveLoop_sound {base kin rA rem : Int} {abM onlyM : Bool} {cs : List BinRec}
    (h : checkM2AboveLoop base kin rA rem abM onlyM cs = true)
    {c : BinRec} (hc : c ∈ cs)
    (huse : (if onlyM then c.2.2.1 else !(abM && c.2.2.1)) = true) (hrem : rem ≤ c.1) :
    0 ≤ base + (c.2.2.2.2.2 - rA * c.2.1 + kin * c.1) := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    simp only [checkM2AboveLoop, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hmem
    · have hr : isNN (c.1 - rem) = true := (isNN_iff _).mpr (by omega)
      simp only [huse, hr] at h
      exact (isNN_iff _).mp h.1
    · exact ih h.2 hmem

theorem checkM2BandLoop_sound {base rA sLoB sHiB : Int} {cs : List BinRec}
    (h : checkM2BandLoop base rA sLoB sHiB cs = true)
    {c : BinRec} (hc : c ∈ cs) (hlo : sLoB + c.1 < cScale) (hhi : cScale < sHiB + c.2.1) :
    0 ≤ base + (c.2.2.2.2.2 - rA * c.2.1) := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    simp only [checkM2BandLoop, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hmem
    · have h1 : isNN (cScale - 1 - (sLoB + c.1)) = true := (isNN_iff _).mpr (by omega)
      have h2 : isNN (sHiB + c.2.1 - (cScale + 1)) = true := (isNN_iff _).mpr (by omega)
      simp only [h1, h2] at h
      exact (isNN_iff _).mp h.1
    · exact ih h.2 hmem

theorem checkM2_all_ok : binRecs.all checkM2Row = true := by
  have hsplit : binRecs =
      (binRecs.drop 0).take 5 ++ (binRecs.drop 5).take 5 ++ (binRecs.drop 10).take 5 ++
      (binRecs.drop 15).take 5 ++ (binRecs.drop 20).take 5 ++ (binRecs.drop 25).take 5 ++
      (binRecs.drop 30).take 5 ++ (binRecs.drop 35).take 5 ++ (binRecs.drop 40).take 5 ++
      (binRecs.drop 45).take 5 ++ (binRecs.drop 50).take 5 ++ (binRecs.drop 55).take 5 ++
      (binRecs.drop 60).take 5 ++ (binRecs.drop 65).take 5 ++ (binRecs.drop 70).take 5 ++
      binRecs.drop 75 := by rfl
  rw [hsplit]
  simp only [List.all_append, checkM2_s0, checkM2_s1, checkM2_s2, checkM2_s3, checkM2_s4,
    checkM2_s5, checkM2_s6, checkM2_s7, checkM2_s8, checkM2_s9, checkM2_s10, checkM2_s11,
    checkM2_s12, checkM2_s13, checkM2_s14, checkM2_s15, Bool.and_self]

theorem node_m2_sound {a b c : BinRec}
    (ha : a ∈ binRecs) (hb : b ∈ binRecs) (hc : c ∈ binRecs)
    {ca cb cc q : ℝ}
    (hloa : (a.1 : ℝ) / 10000 ≤ ca) (hhia : ca ≤ (a.2.1 : ℝ) / 10000)
    (hlob : (b.1 : ℝ) / 10000 ≤ cb) (hhib : cb ≤ (b.2.1 : ℝ) / 10000)
    (hloc : (c.1 : ℝ) / 10000 ≤ cc) (hhic : cc ≤ (c.2.1 : ℝ) / 10000)
    (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 ca)
    (hra : 0 ≤ (a.2.2.2.2.1 : ℝ)) (hrb : 0 ≤ (b.2.2.2.2.1 : ℝ)) (hrc : 0 ≤ (c.2.2.2.2.1 : ℝ))
    (hlrb : (b.2.2.2.2.2 : ℝ) = (b.1 : ℝ) * (b.2.2.2.2.1 : ℝ))
    (hlrc : (c.2.2.2.2.2 : ℝ) = (c.1 : ℝ) * (c.2.2.2.2.1 : ℝ))
    (hq : (let kin := if a.2.2.1 && b.2.2.1 && c.2.2.1 then kinM else kinO
           let kout := if a.2.2.1 then koutM else koutO
           if ca + cb + cc ≤ 1 then ((kout : ℝ) / 1000000) * (1 - (ca + cb + cc))
           else ((kin : ℝ) / 1000000) * ((ca + cb + cc) - 1)) ≤ q) :
    0 ≤ phi0 ca - (muInt : ℝ) / 1000000 + q +
        cb * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
        cc * ((c.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
  have hrow := List.all_eq_true.mp checkM2_all_ok a ha
  have hpair := List.all_eq_true.mp hrow b hb
  simp only [checkM2Pair, Bool.and_eq_true] at hpair
  obtain ⟨⟨⟨hBelow, hAboveO⟩, hAboveM⟩, hBand⟩ := hpair
  set sLo : Int := a.1 + b.1 + c.1
  set sHi : Int := a.2.1 + b.2.1 + c.2.1
  have hcs_i : cScale = 10000 := rfl
  have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
  dsimp only [] at hq
  rw [apply_ite (Int.cast : Int → ℝ), apply_ite (Int.cast : Int → ℝ)] at hq
  have h10b : (0 : ℝ) < 10000000000 := by norm_num
  have htb : ((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) -
      ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000) ≤
      cb * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
    have h1 := mul_le_mul_of_nonneg_right hlob (div_nonneg hrb (by norm_num : (0 : ℝ) ≤ 1000000))
    have h2 := mul_le_mul_of_nonneg_right hhib (div_nonneg hra (by norm_num : (0 : ℝ) ≤ 1000000))
    linarith
  have htc : ((c.1 : ℝ) / 10000) * ((c.2.2.2.2.1 : ℝ) / 1000000) -
      ((c.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000) ≤
      cc * ((c.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
    have h1 := mul_le_mul_of_nonneg_right hloc (div_nonneg hrc (by norm_num : (0 : ℝ) ≤ 1000000))
    have h2 := mul_le_mul_of_nonneg_right hhic (div_nonneg hra (by norm_num : (0 : ℝ) ≤ 1000000))
    linarith
  by_cases hs1 : sHi ≤ cScale
  · have hrem : c.2.1 ≤ cScale - a.2.1 - b.2.1 := by omega
    have hnn_i := checkM2BelowLoop_sound hBelow hc hrem
    have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + (b.2.2.2.2.2 - a.2.2.2.2.1 * b.2.1) +
        (if a.2.2.1 then koutM else koutO) * (cScale - a.2.1 - b.2.1) +
        (c.2.2.2.2.2 - a.2.2.2.2.1 * c.2.1 - (if a.2.2.1 then koutM else koutO) * c.2.1) : Int) : ℝ) := by
      exact_mod_cast hnn_i
    have hdiv := div_nonneg hnn h10b.le
    push_cast at hdiv; rw [hcs, hlrb, hlrc] at hdiv
    have hsum_le1 : ca + cb + cc ≤ 1 := by
      have : (sHi : ℝ) ≤ 10000 := by exact_mod_cast (by omega : sHi ≤ 10000)
      push_cast [sHi] at this; linarith
    simp only [hsum_le1, ↓reduceIte] at hq
    have hkout_nn : 0 ≤ (if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) / 1000000 := by
      split_ifs <;> norm_num [koutM, koutO]
    have hq_lb : ((if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) / 1000000) *
        (1 - ((a.2.1 : ℝ) + (b.2.1 : ℝ) + (c.2.1 : ℝ)) / 10000) ≤
        ((if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) / 1000000) * (1 - (ca + cb + cc)) :=
      mul_le_mul_of_nonneg_left (by linarith) hkout_nn
    have hdiv_eq : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 +
        ((b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (b.2.1 : ℝ)) +
        (if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) * (10000 - (a.2.1 : ℝ) - (b.2.1 : ℝ)) +
        ((c.1 : ℝ) * (c.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (c.2.1 : ℝ) -
          (if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) * (c.2.1 : ℝ))) / 10000000000 =
        ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
        (((if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) / 1000000) *
          (1 - ((a.2.1 : ℝ) + (b.2.1 : ℝ) + (c.2.1 : ℝ)) / 10000)) +
        (((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) -
          ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) +
        (((c.1 : ℝ) / 10000) * ((c.2.2.2.2.1 : ℝ) / 1000000) -
          ((c.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) := by ring
    rw [hdiv_eq] at hdiv
    linarith [hdiv, hq_lb, hq, hphi, htb, htc]
  · by_cases hs2 : cScale ≤ sLo
    · have hrem : cScale - a.1 - b.1 ≤ c.1 := by omega
      have hsum_ge1 : 1 ≤ ca + cb + cc := by
        have : (10000 : ℝ) ≤ (sLo : ℝ) := by exact_mod_cast (by omega : 10000 ≤ sLo)
        push_cast [sLo] at this; linarith
      have hq_ge : ((if a.2.2.1 && b.2.2.1 && c.2.2.1 then (kinM : ℝ) else (kinO : ℝ)) / 1000000) *
          ((ca + cb + cc) - 1) ≤ q := by
        by_cases hle : ca + cb + cc ≤ 1
        · simp only [hle, ↓reduceIte] at hq
          have heq : ca + cb + cc = 1 := le_antisymm hle hsum_ge1
          rw [heq] at hq ⊢; simp at hq ⊢; exact hq
        · simp only [hle, ↓reduceIte] at hq; exact hq
      by_cases hM : (a.2.2.1 && b.2.2.1 && c.2.2.1) = true
      · simp only [Bool.and_eq_true] at hM
        have habM : (a.2.2.1 && b.2.2.1) = true := by simp [hM.1.1, hM.1.2]
        rw [habM] at hAboveM; simp only [Bool.not_true, Bool.false_or] at hAboveM
        have hnn_i := checkM2AboveLoop_sound hAboveM hc (by simp [hM.2]) hrem
        have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + (b.2.2.2.2.2 - a.2.2.2.2.1 * b.2.1) +
            kinM * (a.1 + b.1 - cScale) +
            (c.2.2.2.2.2 - a.2.2.2.2.1 * c.2.1 + kinM * c.1) : Int) : ℝ) := by
          exact_mod_cast hnn_i
        have hdiv := div_nonneg hnn h10b.le
        push_cast at hdiv; rw [hcs, hlrb, hlrc] at hdiv
        rw [show (a.2.2.1 && b.2.2.1 && c.2.2.1) = true by simp [hM.1.1, hM.1.2, hM.2]] at hq_ge
        simp only [↓reduceIte] at hq_ge
        have hkin_nn : 0 ≤ (kinM : ℝ) / 1000000 := by norm_num [kinM]
        have hq_lb : ((kinM : ℝ) / 1000000) * (((a.1 : ℝ) + (b.1 : ℝ) + (c.1 : ℝ)) / 10000 - 1) ≤
            ((kinM : ℝ) / 1000000) * ((ca + cb + cc) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hkin_nn
        have hdiv_eq : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 +
            ((b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (b.2.1 : ℝ)) +
            (kinM : ℝ) * ((a.1 : ℝ) + (b.1 : ℝ) - 10000) +
            ((c.1 : ℝ) * (c.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (c.2.1 : ℝ) +
              (kinM : ℝ) * (c.1 : ℝ))) / 10000000000 =
            ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
            (((kinM : ℝ) / 1000000) * (((a.1 : ℝ) + (b.1 : ℝ) + (c.1 : ℝ)) / 10000 - 1)) +
            (((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) -
              ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) +
            (((c.1 : ℝ) / 10000) * ((c.2.2.2.2.1 : ℝ) / 1000000) -
              ((c.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) := by ring
        rw [hdiv_eq] at hdiv
        linarith [hdiv, hq_lb, hq_ge, hphi, htb, htc]
      · have hnot_all : (!(a.2.2.1 && b.2.2.1 && c.2.2.1)) = true := by simp [hM]
        have hnot_ab_c : (!((a.2.2.1 && b.2.2.1) && c.2.2.1)) = true := by
          simpa [Bool.and_assoc] using hnot_all
        have hnn_i := checkM2AboveLoop_sound hAboveO hc (by simpa using hnot_ab_c) hrem
        have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + (b.2.2.2.2.2 - a.2.2.2.2.1 * b.2.1) +
            kinO * (a.1 + b.1 - cScale) +
            (c.2.2.2.2.2 - a.2.2.2.2.1 * c.2.1 + kinO * c.1) : Int) : ℝ) := by
          exact_mod_cast hnn_i
        have hdiv := div_nonneg hnn h10b.le
        push_cast at hdiv; rw [hcs, hlrb, hlrc] at hdiv
        rw [show (a.2.2.1 && b.2.2.1 && c.2.2.1) = false from Bool.eq_false_iff.mpr hM] at hq_ge
        simp only [Bool.false_eq_true, ↓reduceIte] at hq_ge
        have hkin_nn : 0 ≤ (kinO : ℝ) / 1000000 := by norm_num [kinO]
        have hq_lb : ((kinO : ℝ) / 1000000) * (((a.1 : ℝ) + (b.1 : ℝ) + (c.1 : ℝ)) / 10000 - 1) ≤
            ((kinO : ℝ) / 1000000) * ((ca + cb + cc) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hkin_nn
        have hdiv_eq : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 +
            ((b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (b.2.1 : ℝ)) +
            (kinO : ℝ) * ((a.1 : ℝ) + (b.1 : ℝ) - 10000) +
            ((c.1 : ℝ) * (c.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (c.2.1 : ℝ) +
              (kinO : ℝ) * (c.1 : ℝ))) / 10000000000 =
            ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
            (((kinO : ℝ) / 1000000) * (((a.1 : ℝ) + (b.1 : ℝ) + (c.1 : ℝ)) / 10000 - 1)) +
            (((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) -
              ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) +
            (((c.1 : ℝ) / 10000) * ((c.2.2.2.2.1 : ℝ) / 1000000) -
              ((c.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) := by ring
        rw [hdiv_eq] at hdiv
        linarith [hdiv, hq_lb, hq_ge, hphi, htb, htc]
    · have hnn_i := checkM2BandLoop_sound hBand hc (by omega) (by omega)
      have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + (b.2.2.2.2.2 - a.2.2.2.2.1 * b.2.1) +
          (c.2.2.2.2.2 - a.2.2.2.2.1 * c.2.1) : Int) : ℝ) := by exact_mod_cast hnn_i
      have hdiv := div_nonneg hnn h10b.le
      push_cast at hdiv; rw [hcs, hlrb, hlrc] at hdiv
      have hdiv_eq : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 +
          ((b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (b.2.1 : ℝ)) +
          ((c.1 : ℝ) * (c.2.2.2.2.1 : ℝ) - (a.2.2.2.2.1 : ℝ) * (c.2.1 : ℝ))) / 10000000000 =
          ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
          (((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) -
            ((b.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) +
          (((c.1 : ℝ) / 10000) * ((c.2.2.2.2.1 : ℝ) / 1000000) -
            ((c.2.1 : ℝ) / 10000) * ((a.2.2.2.2.1 : ℝ) / 1000000)) := by ring
      rw [hdiv_eq] at hdiv
      have hq_nn : 0 ≤ q := by
        refine le_trans ?_ hq
        by_cases hle : ca + cb + cc ≤ 1
        · simp only [hle, ↓reduceIte]
          have hkout : 0 ≤ (if a.2.2.1 then (koutM : ℝ) else (koutO : ℝ)) / 1000000 := by
            split_ifs <;> norm_num [koutM, koutO]
          exact mul_nonneg hkout (sub_nonneg.mpr hle)
        · simp only [hle, ↓reduceIte]
          have hkin : 0 ≤ (if a.2.2.1 && b.2.2.1 && c.2.2.1 then (kinM : ℝ) else (kinO : ℝ)) / 1000000 := by
            split_ifs <;> norm_num [kinM, kinO]
          exact mul_nonneg hkin (sub_nonneg.mpr (le_of_not_ge hle))
      linarith [hdiv, hq_nn, hphi, htb, htc]

theorem node_outside_core_sound {c S q rSum : ℝ}
    (hc : 0 < c) (hout : c < 289 / 1000 ∨ 478 / 1000 < c)
    (_hS : 0 ≤ S) (hrS : 0 ≤ rSum)
    (hq : (if S ≤ 1 then 0 else ((57500 : ℝ) / 1000000) * (S - 1)) ≤ q) :
    0 ≤ phi0 c - 394 / 100000 + q + (rSum - (26000 / 1000000) * S) := by
  have hphi := bcore_phi0_ge_req hc hout
  split_ifs at hq with hle
  · linarith
  · linarith

theorem node_s_out_collapse {phi μ kout kin cap ri ci sIn sOut rInSum q : ℝ}
    (hkin : 0 ≤ kin) (hri_le : ri ≤ cap)
    (hsOut : 0 ≤ sOut)
    (h0 : 0 ≤ phi - μ + (if ci + sIn ≤ 1 then kout * (1 - (ci + sIn)) else kin * ((ci + sIn) - 1)) +
          (rInSum - ri * sIn))
    (h1 : ci + sIn < 1 → 0 ≤ phi - μ + (rInSum - ri * sIn) + (1 - (ci + sIn)) * (cap - ri))
    (hq : (if ci + sIn + sOut ≤ 1 then kout * (1 - (ci + sIn + sOut))
           else kin * ((ci + sIn + sOut) - 1)) ≤ q) :
    0 ≤ phi - μ + q + (rInSum - ri * sIn) + sOut * (cap - ri) := by
  have hgap : 0 ≤ cap - ri := sub_nonneg.mpr hri_le
  by_cases hsum : ci + sIn + sOut ≤ 1
  · simp only [hsum, ↓reduceIte] at hq
    have hsum0 : ci + sIn ≤ 1 := by linarith
    simp only [hsum0, ↓reduceIte] at h0
    rcases eq_or_lt_of_le hsum0 with heq | hlt
    · have hs0 : sOut = 0 := by linarith
      rw [hs0] at hq ⊢; linarith
    · set d : ℝ := 1 - (ci + sIn)
      have hs_le : sOut ≤ d := by linarith
      have hring2 : kout * (1 - (ci + sIn + sOut)) + sOut * (cap - ri) =
          kout * d + sOut * (cap - ri - kout) := by dsimp only [d]; ring
      by_cases hslope : 0 ≤ cap - ri - kout
      · have : 0 ≤ sOut * (cap - ri - kout) := mul_nonneg hsOut hslope
        linarith [h0, hq, hring2, this]
      · have h1' : d * (cap - ri - kout) ≤ sOut * (cap - ri - kout) :=
          mul_le_mul_of_nonpos_right hs_le (le_of_not_ge hslope)
        have hring3 : kout * d + d * (cap - ri - kout) = d * (cap - ri) := by ring
        have hend := h1 hlt
        linarith [hend, h1', hq, hring2, hring3]
  · simp only [hsum, ↓reduceIte] at hq
    have hge1 : 1 ≤ ci + sIn + sOut := le_of_not_ge hsum
    have hkin_term : 0 ≤ kin * ((ci + sIn + sOut) - 1) := mul_nonneg hkin (sub_nonneg.mpr hge1)
    have hout_term : 0 ≤ sOut * (cap - ri) := mul_nonneg hsOut hgap
    by_cases hlt : ci + sIn < 1
    · have hend := h1 hlt
      have hs_ge : 1 - (ci + sIn) ≤ sOut := by linarith
      have hmul : (1 - (ci + sIn)) * (cap - ri) ≤ sOut * (cap - ri) :=
        mul_le_mul_of_nonneg_right hs_ge hgap
      linarith [hend, hmul, hq, hkin_term]
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with heq | hgt
      · have hle0 : ci + sIn ≤ 1 := heq.symm.le
        simp only [hle0, ↓reduceIte] at h0
        rw [← heq] at h0
        linarith [h0, hq, hkin_term, hout_term]
      · have hnle : ¬(ci + sIn ≤ 1) := not_le.mpr hgt
        simp only [hnle, ↓reduceIte] at h0
        have hkin_inc : kin * ((ci + sIn) - 1) ≤ kin * ((ci + sIn + sOut) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hkin
        linarith [h0, hq, hkin_inc, hout_term]

theorem minSOutTerm_le_zero (lim : Int) (bs : List BinRec) : minSOutTerm lim bs ≤ 0 := by
  induction bs with
  | nil => exact le_rfl
  | cons c rest ih =>
    simp only [minSOutTerm]
    split_ifs
    · exact le_trans (min_le_right _ _) ih
    · exact ih

theorem minSOutTerm_le {lim : Int} {bs : List BinRec} {c : BinRec}
    (hc : c ∈ bs) (hlt : c.1 < lim) : minSOutTerm lim bs ≤ c.2.2.2.2.2 - 26000 * c.2.1 := by
  induction bs with
  | nil => cases hc
  | cons d rest ih =>
    simp only [minSOutTerm]
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp only [hlt, ↓reduceIte]; exact min_le_left _ _
    · split_ifs
      · exact le_trans (min_le_right _ _) (ih hmem)
      · exact ih hmem

theorem checkSOutEndpointM2_ok : binRecs.all checkSOutEndpointM2Row = true := by
  have hsplit : binRecs =
      (binRecs.drop 0).take 5 ++ (binRecs.drop 5).take 5 ++ (binRecs.drop 10).take 5 ++
      (binRecs.drop 15).take 5 ++ (binRecs.drop 20).take 5 ++ (binRecs.drop 25).take 5 ++
      (binRecs.drop 30).take 5 ++ (binRecs.drop 35).take 5 ++ (binRecs.drop 40).take 5 ++
      (binRecs.drop 45).take 5 ++ (binRecs.drop 50).take 5 ++ (binRecs.drop 55).take 5 ++
      (binRecs.drop 60).take 5 ++ (binRecs.drop 65).take 5 ++ (binRecs.drop 70).take 5 ++
      binRecs.drop 75 := by rfl
  rw [hsplit]
  simp only [List.all_append, checkSOutEndpointM2_s0, checkSOutEndpointM2_s1,
    checkSOutEndpointM2_s2, checkSOutEndpointM2_s3, checkSOutEndpointM2_s4,
    checkSOutEndpointM2_s5, checkSOutEndpointM2_s6, checkSOutEndpointM2_s7,
    checkSOutEndpointM2_s8, checkSOutEndpointM2_s9, checkSOutEndpointM2_s10,
    checkSOutEndpointM2_s11, checkSOutEndpointM2_s12, checkSOutEndpointM2_s13,
    checkSOutEndpointM2_s14, checkSOutEndpointM2_s15, Bool.and_self]

end ReverseBrunnMinkowskiLB
