module

public import ReverseBrunnMinkowskiLB.B4IntegralSound
public import ReverseBrunnMinkowskiLB.TransferCertFull
public import ReverseBrunnMinkowskiLB.TransferCertSound
public import ReverseBrunnMinkowskiLB.ComponentTheorem
public import ReverseBrunnMinkowskiLB.BartheIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Matrix.Spectrum


open scoped BigOperators Matrix
open Real Matrix Finset Set MeasureTheory

public section

namespace ReverseBrunnMinkowskiLB


@[expose] def lookupPhiY (x : Int) : List (Int × Int) → Int
  | [] => -1
  | p :: rest => if p.1 == x then p.2 else lookupPhiY x rest

@[expose] def checkBinPhi0 (a : BinRec) : Bool :=
  if a.2.2.2.1 <= 0 then true
  else
    let yL := lookupPhiY a.1 phiEndpointTable
    let yH := lookupPhiY a.2.1 phiEndpointTable
    decide (0 < a.1 && a.1 < a.2.1 && (a.2.1 <= 3650 || 3710 <= a.1) &&
      0 <= yL && 0 <= yH &&
      (a.2.2.2.1 + yL) * (a.1 * 27182818286) <= 100000000000000000000 &&
      (a.2.2.2.1 + yH) * (a.2.1 * 27182818286) <= 100000000000000000000)

@[expose] def checkBinRecChain (cur hi : Int) : List BinRec → Bool
  | [] => decide (cur == hi)
  | a :: rest => decide (a.1 == cur && a.1 < a.2.1) && checkBinRecChain a.2.1 hi rest

@[expose] def checkBinRecProps (a : BinRec) : Bool :=
  decide (2890 <= a.1 && a.1 < a.2.1 && a.2.1 <= 4780 &&
    0 <= a.2.2.2.2.1 && a.2.2.2.2.1 <= 26000 &&
    a.2.2.2.2.2 == a.1 * a.2.2.2.2.1 &&
    (!a.2.2.1 || (3300 <= a.1 && a.2.1 <= 4100)))

private theorem binRecs_phi0_ok : binRecs.all checkBinPhi0 = true := by decide +kernel
private theorem binRecs_chain_ok : checkBinRecChain 2890 4780 binRecs = true := by decide +kernel
private theorem binRecs_props_ok : binRecs.all checkBinRecProps = true := by decide +kernel

private lemma lookupPhiY_mem {x : Int} {eps : List (Int × Int)}
    (h : 0 ≤ lookupPhiY x eps) : (x, lookupPhiY x eps) ∈ eps := by
  induction eps with
  | nil => simp [lookupPhiY] at h
  | cons p rest ih =>
    simp only [lookupPhiY] at h ⊢
    by_cases hp : (p.1 == x) = true
    · simp only [hp, ↓reduceIte]
      have hx : p.1 = x := beq_iff_eq.mp hp
      rcases p with ⟨px, py⟩
      dsimp only at hx ⊢; subst hx
      exact List.mem_cons_self ..
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

private lemma checkTaylor12_sound {xI yI : Int} (hx : 0 < xI) (hy : 0 ≤ yI)
    (hok : checkTaylor12 xI yI = true) :
    -(yI : ℝ) / 1000000 ≤ Real.log ((xI : ℝ) / 10000) := by
  set sc : Nat := 1000000000
  set y : Nat := yI.toNat * 1000
  let go : Nat × Nat × Nat → Nat → Nat × Nat × Nat := fun (s, t, k) _ =>
    let k1 := k + 1
    let t1 := t * y / (sc * k1)
    (s + t1, t1, k1)
  set yR : ℝ := (yI : ℝ) / 1000000
  have hyR_nn : 0 ≤ yR := div_nonneg (by exact_mod_cast hy) (by norm_num)
  have hsc_pos : (0 : ℝ) < (sc : ℝ) := by dsimp only [sc]; norm_num
  have hy_eq : (y : ℝ) / (sc : ℝ) = yR := by
    dsimp only [y, sc, yR]
    have hto : ((yI.toNat : Nat) : ℝ) = (yI : ℝ) := by
      have : (yI.toNat : Int) = yI := Int.toNat_of_nonneg hy
      exact_mod_cast this
    push_cast; rw [hto]; ring
  have hfold : ∀ (m : Nat),
      let r := (List.range m).foldl go (sc, sc, 0)
      r.2.2 = m ∧
      (r.2.1 : ℝ) / (sc : ℝ) ≤ yR ^ m / (m.factorial : ℝ) ∧
      (r.1 : ℝ) / (sc : ℝ) ≤ ∑ j ∈ Finset.range (m + 1), yR ^ j / (j.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_, ?_⟩
      · simp
      · simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hprev : (List.range m).foldl go (sc, sc, 0) with ⟨s0, t0, k0⟩
      rw [hprev] at ih
      obtain ⟨hk0, ht0, hs0⟩ := ih
      dsimp only [go]
      subst hk0
      have hk1_pos : (0 : ℝ) < ((k0 + 1 : Nat) : ℝ) := by positivity
      have ht1_le : ((t0 * y / (sc * (k0 + 1)) : Nat) : ℝ) / (sc : ℝ) ≤
          yR ^ (k0 + 1) / ((k0 + 1).factorial : ℝ) := by
        have hnat : ((t0 * y / (sc * (k0 + 1)) : Nat) : ℝ) * ((sc * (k0 + 1) : Nat) : ℝ) ≤
            ((t0 * y : Nat) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (t0 * y) (sc * (k0 + 1))
        have hdiv : ((t0 * y / (sc * (k0 + 1)) : Nat) : ℝ) / (sc : ℝ) ≤
            ((t0 : ℝ) / (sc : ℝ)) * ((y : ℝ) / (sc : ℝ)) / ((k0 + 1 : Nat) : ℝ) := by
          have h1 : ((t0 * y / (sc * (k0 + 1)) : Nat) : ℝ) ≤
              ((t0 * y : Nat) : ℝ) / ((sc * (k0 + 1) : Nat) : ℝ) :=
            (le_div_iff₀ (by positivity)).mpr hnat
          have h2 := div_le_div_of_nonneg_right h1 hsc_pos.le
          refine h2.trans_eq ?_
          push_cast; field_simp [hsc_pos.ne', hk1_pos.ne']
        rw [hy_eq] at hdiv
        have hstep : ((t0 : ℝ) / (sc : ℝ)) * yR / ((k0 + 1 : Nat) : ℝ) ≤
            (yR ^ k0 / (k0.factorial : ℝ)) * yR / ((k0 + 1 : Nat) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht0 hyR_nn) hk1_pos.le
        have hfac : (yR ^ k0 / (k0.factorial : ℝ)) * yR / ((k0 + 1 : Nat) : ℝ) =
            yR ^ (k0 + 1) / ((k0 + 1).factorial : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have hkf : (k0.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k0)
          field_simp [hkf, hk1_pos.ne']
        exact hdiv.trans (hstep.trans_eq hfac)
      refine ⟨rfl, ht1_le, ?_⟩
      rw [Nat.cast_add, add_div, Finset.sum_range_succ]
      linarith only [hs0, ht1_le]
  have h11 := hfold 11
  rcases hres : (List.range 11).foldl go (sc, sc, 0) with ⟨s11, t11, k11⟩
  rw [hres] at h11
  have hnn : (0 : Int) ≤ (s11 : Int) * xI - (10000 * sc : Int) := by
    unfold checkTaylor12 at hok
    have hok' : isNN (((List.range 11).foldl go (sc, sc, 0)).1 * xI - (10000 * sc : Int)) = true := hok
    rw [hres] at hok'
    exact (isNN_iff _).mp hok'
  have hprod : (10000 : ℝ) * (sc : ℝ) ≤ (s11 : ℝ) * (xI : ℝ) := by
    have : (10000 * (sc : Int) : Int) ≤ (s11 : Int) * xI := by omega
    exact_mod_cast this
  have hxR : (0 : ℝ) < (xI : ℝ) := by exact_mod_cast hx
  have hexp_ge : (10000 : ℝ) / (xI : ℝ) ≤ Real.exp yR := by
    have h1 : (10000 : ℝ) / (xI : ℝ) ≤ (s11 : ℝ) / (sc : ℝ) := by
      rw [div_le_div_iff₀ hxR hsc_pos]; linarith only [hprod]
    exact h1.trans (h11.2.2.trans (Real.sum_le_exp_of_nonneg hyR_nn 12))
  rw [← Real.exp_le_exp, Real.exp_log (div_pos hxR (by norm_num))]
  have hneg : Real.exp (-(yI : ℝ) / 1000000) = (Real.exp yR)⁻¹ := by
    dsimp only [yR]; rw [neg_div, Real.exp_neg]
  rw [hneg]
  calc (Real.exp yR)⁻¹ ≤ ((10000 : ℝ) / (xI : ℝ))⁻¹ := inv_anti₀ (div_pos (by norm_num) hxR) hexp_ge
    _ = (xI : ℝ) / 10000 := by field_simp [hxR.ne']

theorem phi0_bin_sound {a : BinRec} (ha : a ∈ binRecs) {c : ℝ}
    (hlo : (a.1 : ℝ) / 10000 ≤ c) (hhi : c ≤ (a.2.1 : ℝ) / 10000) :
    (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 c := by
  have hok := List.all_eq_true.mp binRecs_phi0_ok a ha
  unfold checkBinPhi0 at hok
  by_cases hneg : a.2.2.2.1 ≤ 0
  · have hpr := List.all_eq_true.mp binRecs_props_ok a ha
    unfold checkBinRecProps at hpr
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hpr
    have hc_pos : 0 < c := lt_of_lt_of_le (div_pos (by exact_mod_cast (by omega : 0 < a.1)) (by norm_num)) hlo
    have hle0 : (a.2.2.2.1 : ℝ) / 1000000 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (by norm_num)
    exact hle0.trans (phi0_nonneg hc_pos)
  · have hnegF : decide (a.2.2.2.1 ≤ 0) = false := by simp only [decide_eq_false_iff_not]; exact hneg
    simp only [hneg, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨ha1_pos, hab_lt⟩, hno_e⟩, hyL_nn⟩, hyH_nn⟩, hchkL⟩, hchkH⟩ := hok
    have hpt : ∀ (xI yI : Int), 0 < xI → 0 ≤ yI → (xI, yI) ∈ phiEndpointTable →
        (a.2.2.2.1 + yI) * (xI * 27182818286) ≤ 100000000000000000000 →
        (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 ((xI : ℝ) / 10000) := by
      intro xI yI hxI hyI hmem hchk
      have ht := List.all_eq_true.mp phiEndpoint_taylor_ok (xI, yI) hmem
      have hlog := checkTaylor12_sound hxI hyI ht
      have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hxR : (0 : ℝ) < (xI : ℝ) := by exact_mod_cast hxI
      have hterm2 : (10000 : ℝ) / ((xI : ℝ) * 2.7182818286) ≤ Real.exp (-1) / ((xI : ℝ) / 10000) := by
        rw [Real.exp_neg]
        have heq : (Real.exp 1)⁻¹ / ((xI : ℝ) / 10000) = 10000 / ((xI : ℝ) * Real.exp 1) := by
          field_simp [he_pos.ne', hxR.ne']
        rw [heq]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hxR he_pos) (mul_le_mul_of_nonneg_left he_lt.le hxR.le)
      have hchkR : ((a.2.2.2.1 : ℝ) + (yI : ℝ)) * ((xI : ℝ) * 27182818286) ≤ 100000000000000000000 := by
        exact_mod_cast hchk
      have hcomb : (a.2.2.2.1 : ℝ) / 1000000 ≤ -(yI : ℝ) / 1000000 + 10000 / ((xI : ℝ) * 2.7182818286) := by
        have hposD : (0 : ℝ) < (xI : ℝ) * 2.7182818286 := by positivity
        rw [show (a.2.2.2.1 : ℝ) / 1000000 ≤ -(yI : ℝ) / 1000000 + 10000 / ((xI : ℝ) * 2.7182818286) ↔
            ((a.2.2.2.1 : ℝ) + (yI : ℝ)) / 1000000 ≤ 10000 / ((xI : ℝ) * 2.7182818286) by constructor <;> intro h <;> linarith]
        rw [div_le_div_iff₀ (by norm_num) hposD]
        nlinarith only [hchkR]
      unfold phi0; linarith only [hlog, hterm2, hcomb]
    have hL := hpt a.1 (lookupPhiY a.1 phiEndpointTable) ha1_pos hyL_nn (lookupPhiY_mem hyL_nn) hchkL
    have hH := hpt a.2.1 (lookupPhiY a.2.1 phiEndpointTable) (by omega) hyH_nn (lookupPhiY_mem hyH_nn) hchkH
    have hmin := phi0_min_on_Icc (div_pos (by exact_mod_cast ha1_pos) (by norm_num)) ⟨hlo, hhi⟩
    have hnot_in : ¬((a.1 : ℝ) / 10000 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ (a.2.1 : ℝ) / 10000) := by
      intro ⟨h1, h2⟩
      have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rcases hno_e with hle | hge
      · have ha2 : (a.2.1 : ℝ) / 10000 ≤ 3650 / 10000 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
        have he1 : (3650 : ℝ) / 10000 < Real.exp (-1) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) he_pos]; linarith
        linarith
      · have ha1 : 3710 / 10000 ≤ (a.1 : ℝ) / 10000 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hge) (by norm_num)
        have he2 : Real.exp (-1) < (3710 : ℝ) / 10000 := by
          rw [Real.exp_neg, inv_lt_comm₀ he_pos (by norm_num)]; linarith
        linarith
    simp only [hnot_in, ↓reduceIte] at hmin
    exact (le_min hL hH).trans hmin

private lemma checkBinRecChain_le {lo hi : Int} {bs : List BinRec}
    (hch : checkBinRecChain lo hi bs = true) : lo ≤ hi := by
  induction bs generalizing lo with
  | nil => simp only [checkBinRecChain, decide_eq_true_eq, beq_iff_eq] at hch; omega
  | cons a rest ih =>
    simp only [checkBinRecChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
    have := ih hch.2; omega

theorem binRecs_covers {c : ℝ} (hc_lo : (2890 : ℝ) / 10000 ≤ c) (hc_hi : c ≤ (4780 : ℝ) / 10000) :
    ∃ a ∈ binRecs, (a.1 : ℝ) / 10000 ≤ c ∧ c ≤ (a.2.1 : ℝ) / 10000 := by
  have hgen : ∀ (lo hi : Int) (bs : List BinRec), lo < hi → checkBinRecChain lo hi bs = true →
      (lo : ℝ) / 10000 ≤ c → c ≤ (hi : ℝ) / 10000 →
      ∃ a ∈ bs, (a.1 : ℝ) / 10000 ≤ c ∧ c ≤ (a.2.1 : ℝ) / 10000 := by
    intro lo hi bs
    induction bs generalizing lo with
    | nil =>
      intro hlt hch _ _
      simp only [checkBinRecChain, decide_eq_true_eq, beq_iff_eq] at hch; omega
    | cons a rest ih =>
      intro hlt hch hclo hchi
      simp only [checkBinRecChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
      obtain ⟨⟨ha1, halt⟩, hrest⟩ := hch
      by_cases hle : c ≤ (a.2.1 : ℝ) / 10000
      · exact ⟨a, List.mem_cons_self .., by rw [ha1]; exact hclo, hle⟩
      · push Not at hle
        cases rest with
        | nil =>
          simp only [checkBinRecChain, decide_eq_true_eq, beq_iff_eq] at hrest
          rw [hrest] at hle; linarith only [hle, hchi]
        | cons a2 rest2 =>
          have hrest' := hrest
          simp only [checkBinRecChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest'
          have hle_hi := checkBinRecChain_le hrest'.2
          obtain ⟨a', ha'_mem, ha'_lo, ha'_hi⟩ := ih a.2.1 (by omega) hrest hle.le hchi
          exact ⟨a', List.mem_cons_of_mem _ ha'_mem, ha'_lo, ha'_hi⟩
  exact hgen 2890 4780 binRecs (by omega) binRecs_chain_ok (by linarith only [hc_lo]) (by linarith only [hc_hi])

private lemma binRec_props {a : BinRec} (ha : a ∈ binRecs) :
    2890 ≤ a.1 ∧ a.1 < a.2.1 ∧ a.2.1 ≤ 4780 ∧
    0 ≤ a.2.2.2.2.1 ∧ a.2.2.2.2.1 ≤ 26000 ∧
    a.2.2.2.2.2 = a.1 * a.2.2.2.2.1 ∧
    (a.2.2.1 = true → 3300 ≤ a.1 ∧ a.2.1 ≤ 4100) := by
  have h := List.all_eq_true.mp binRecs_props_ok a ha
  unfold checkBinRecProps at h
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun hm => ?_⟩
  rcases h7 with hf | hok
  · rw [hm] at hf; cases hf
  · exact hok


theorem node_outside_core_parseval {c sOther rSum q : ℝ}
    (hc : 0 < c) (hout : c < (2890 : ℝ) / 10000 ∨ (4780 : ℝ) / 10000 < c)
    (hs_le : sOther ≤ (4 / 3 : ℝ) * (1 - c)) (hrS : 0 ≤ rSum) (hq : 0 ≤ q) :
    0 ≤ phi0 c - 394 / 100000 + q + (rSum - (26000 / 1000000 : ℝ) * sOther) := by
  have hcap_le : (26000 / 1000000 : ℝ) * sOther ≤ (4 / 3 : ℝ) * (26000 / 1000000) * (1 - c) := by
    have := mul_le_mul_of_nonneg_left hs_le (by norm_num : (0 : ℝ) ≤ 26000 / 1000000)
    linarith only [this]
  rcases hout with hlo | hhi
  ·
    let h : ℝ → ℝ := fun x => phi0 x - (4 / 3 : ℝ) * (26000 / 1000000) * (1 - x)
    have hderiv : ∀ x : ℝ, 0 < x →
        HasDerivAt h ((x - Real.exp (-1)) / x ^ 2 + (4 / 3 : ℝ) * (26000 / 1000000)) x := fun x hx => by
      have h1 := hasDerivAt_phi0 hx
      have h2 : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * (26000 / 1000000) * (1 - t))
          (-((4 / 3 : ℝ) * (26000 / 1000000))) x := by
        have := ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul ((4 / 3 : ℝ) * (26000 / 1000000))
        exact this.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hanti : AntitoneOn h (Ioc (0 : ℝ) (289 / 1000)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (x - Real.exp (-1)) / x ^ 2 + (4 / 3 : ℝ) * (26000 / 1000000))
        (convex_Ioc 0 (289 / 1000)) ?_ ?_ ?_
      · exact fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        exact (hderiv x (interior_subset hx).1).hasDerivWithinAt
      · intro x hx
        have hm := interior_subset hx
        have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have he_inv : (367 : ℝ) / 1000 < Real.exp (-1) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) he_pos]; linarith
        have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hm.1
        have hx2_le : x ^ 2 ≤ (289 / 1000 : ℝ) ^ 2 := by nlinarith [hm.1, hm.2]
        have hnum : x - Real.exp (-1) ≤ -(78 / 1000 : ℝ) := by linarith [hm.2, he_inv]
        have hq_le : (x - Real.exp (-1)) / x ^ 2 ≤ -(78 / 1000 : ℝ) / (289 / 1000 : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hx2_pos (by norm_num)]
          nlinarith [hnum, hx2_le, hx2_pos]
        linarith only [hq_le]
    have hge := hanti ⟨hc, by linarith only [hlo]⟩ ⟨by norm_num, le_rfl⟩ (by linarith only [hlo])
    have h289 := phi0_left_bcore_ge
    dsimp only [h] at hge
    linarith only [hge, h289, hcap_le, hrS, hq]
  · have h478 := bcore_phi0_ge_req hc (Or.inr (by linarith only [hhi]))
    have h1c : (4 / 3 : ℝ) * (26000 / 1000000) * (1 - c) ≤ (4 / 3 : ℝ) * (26000 / 1000000) * (1 - 4780 / 10000) := by
      linarith only [hhi]
    linarith only [h478, h1c, hcap_le, hrS, hq]

theorem node_m34_sound {n : ℕ} {a : BinRec} (ha : a ∈ binRecs)
    {N : Finset (Fin n)} (hcard : N.card = 3 ∨ N.card = 4)
    {c r : Fin n → ℝ} {bOf : Fin n → BinRec}
    (hb_mem : ∀ j ∈ N, bOf j ∈ binRecs)
    (hb_lo : ∀ j ∈ N, ((bOf j).1 : ℝ) / 10000 ≤ c j)
    (hb_hi : ∀ j ∈ N, c j ≤ ((bOf j).2.1 : ℝ) / 10000)
    (hr_eq : ∀ j ∈ N, r j = ((bOf j).2.2.2.2.1 : ℝ) / 1000000)
    {ci q : ℝ} (hlo : (a.1 : ℝ) / 10000 ≤ ci) (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 ci)
    (hq : (let allM := a.2.2.1 && N.toList.all (fun j => (bOf j).2.2.1)
           let kin : ℝ := ((if allM then kinM else kinO : Int) : ℝ) / 1000000
           kin * (ci + (∑ j ∈ N, c j) - 1)) ≤ q) :
    0 ≤ phi0 ci - (muInt : ℝ) / 1000000 + q +
        ∑ j ∈ N, c j * (r j - (a.2.2.2.2.1 : ℝ) / 1000000) := by
  have hrow := List.all_eq_true.mp cert_m34_ok a ha
  simp only [Bool.and_eq_true] at hrow
  obtain ⟨hokO, hokM⟩ := hrow
  have hne : N.Nonempty := Finset.card_pos.mp (by omega)
  have hprA := binRec_props ha
  set allM : Bool := a.2.2.1 && N.toList.all (fun j => (bOf j).2.2.1)
  set kinI : Int := if allM then kinM else kinO
  have hkin_nn : (0 : ℝ) ≤ (kinI : ℝ) / 1000000 := by
    dsimp only [kinI]; split_ifs <;> norm_num [kinM, kinO]
  let term : BinRec → Int := fun b => (kinI + b.2.2.2.2.1) * b.1 - a.2.2.2.2.1 * b.2.1
  obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image N (fun j => term (bOf j)) hne
  have hok_j0 : 0 ≤ (a.2.2.2.1 - muInt) * cScale + kinI * (a.1 - cScale) + (N.card : Int) * term (bOf j0) := by
    by_cases hM : allM = true
    · have hM' : a.2.2.1 = true ∧ ∀ j ∈ N, (bOf j).2.2.1 = true := by
        dsimp only [allM] at hM
        simp only [Bool.and_eq_true, List.all_eq_true, Finset.mem_toList] at hM
        exact hM
      rw [hM'.1] at hokM; simp only [Bool.not_true, Bool.false_or] at hokM
      have hb_ok := List.all_eq_true.mp hokM (bOf j0) (hb_mem j0 hj0_mem)
      rw [hM'.2 j0 hj0_mem] at hb_ok
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, isNN_iff] at hb_ok
      have hki : kinI = kinM := by dsimp only [kinI]; simp [hM]
      rw [hki]
      rcases hcard with hc3 | hc4
      · rw [hc3]; simpa [term, hki] using hb_ok.1
      · rw [hc4]; simpa [term, hki] using hb_ok.2
    · have hki : kinI = kinO := by dsimp only [kinI]; simp [hM]
      have hb_ok := List.all_eq_true.mp hokO (bOf j0) (hb_mem j0 hj0_mem)
      simp only [Bool.and_eq_true, isNN_iff] at hb_ok
      rw [hki]
      rcases hcard with hc3 | hc4
      · rw [hc3]; simpa [term, hki] using hb_ok.1
      · rw [hc4]; simpa [term, hki] using hb_ok.2
  have hsum_term : ((N.card : Int) * term (bOf j0) : ℝ) / 10000000000 ≤
      ∑ j ∈ N, ((kinI : ℝ) / 1000000 + r j - (a.2.2.2.2.1 : ℝ) / 1000000) * c j := by
    have h1 : ((N.card : Int) * term (bOf j0) : ℝ) / 10000000000 =
        ∑ _j ∈ N, (term (bOf j0) : ℝ) / 10000000000 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    refine Finset.sum_le_sum fun j hj => ?_
    have hmj : (term (bOf j0) : ℝ) ≤ (term (bOf j) : ℝ) := by exact_mod_cast hj0_min j hj
    have hprB := binRec_props (hb_mem j hj)
    have hsum_pos : (0 : ℝ) ≤ (kinI : ℝ) / 1000000 + ((bOf j).2.2.2.2.1 : ℝ) / 1000000 :=
      add_nonneg hkin_nn (div_nonneg (by exact_mod_cast hprB.2.2.2.1) (by norm_num))
    have hra_nn : (0 : ℝ) ≤ (a.2.2.2.2.1 : ℝ) / 1000000 :=
      div_nonneg (by exact_mod_cast hprA.2.2.2.1) (by norm_num)
    have hlo_m := mul_le_mul_of_nonneg_left (hb_lo j hj) hsum_pos
    have hhi_m := mul_le_mul_of_nonneg_left (hb_hi j hj) hra_nn
    have hdiv_eq : (term (bOf j) : ℝ) / 10000000000 =
        ((kinI : ℝ) / 1000000 + ((bOf j).2.2.2.2.1 : ℝ) / 1000000) * (((bOf j).1 : ℝ) / 10000) -
        ((a.2.2.2.2.1 : ℝ) / 1000000) * (((bOf j).2.1 : ℝ) / 10000) := by
      dsimp only [term]; push_cast; ring
    have hle1 : (term (bOf j0) : ℝ) / 10000000000 ≤ (term (bOf j) : ℝ) / 10000000000 :=
      div_le_div_of_nonneg_right hmj (by norm_num)
    rw [hr_eq j hj]; linarith only [hle1, hdiv_eq, hlo_m, hhi_m]
  have hokR : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + kinI * (a.1 - cScale) +
      (N.card : Int) * term (bOf j0) : Int) : ℝ) / 10000000000 :=
    div_nonneg (by exact_mod_cast hok_j0) (by norm_num)
  have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
  have hdiv_ok : (0 : ℝ) ≤ ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
      ((kinI : ℝ) / 1000000) * ((a.1 : ℝ) / 10000 - 1) +
      ((N.card : Int) * term (bOf j0) : ℝ) / 10000000000 := by
    push_cast at hokR ⊢; rw [hcs] at hokR; exact hokR.trans_eq (by ring)
  have hci_m : ((kinI : ℝ) / 1000000) * ((a.1 : ℝ) / 10000 - 1) ≤ ((kinI : ℝ) / 1000000) * (ci - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlo]) hkin_nn
  have hsum_rew : ∑ j ∈ N, ((kinI : ℝ) / 1000000 + r j - (a.2.2.2.2.1 : ℝ) / 1000000) * c j =
      ((kinI : ℝ) / 1000000) * (∑ j ∈ N, c j) + ∑ j ∈ N, c j * (r j - (a.2.2.2.2.1 : ℝ) / 1000000) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_rew] at hsum_term
  have hq' : ((kinI : ℝ) / 1000000) * (ci - 1) + ((kinI : ℝ) / 1000000) * (∑ j ∈ N, c j) ≤ q := by
    dsimp only [kinI, allM] at hq ⊢; linarith only [hq]
  linarith only [hdiv_ok, hphi, hci_m, hsum_term, hq']

private lemma sOutEndpoint_m0_sound {a : BinRec} (ha : a ∈ binRecs) {ci : ℝ}
    (hhi : ci ≤ (a.2.1 : ℝ) / 10000) (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 ci) :
    0 ≤ phi0 ci - (muInt : ℝ) / 1000000 +
        (1 - ci) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
  have hmem : ∀ (bs : List BinRec), checkSOutEndpointM0 bs = true → ∀ x ∈ bs,
      0 ≤ (x.2.2.2.1 - muInt) * cScale + (cScale - x.2.1) * (26000 - x.2.2.2.2.1) := by
    intro bs
    induction bs with
    | nil => intro _ _ hx; cases hx
    | cons x rest ih =>
      intro h y hy
      simp only [checkSOutEndpointM0, Bool.and_eq_true, isNN_iff] at h
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact h.1
      · exact ih h.2 y hrest
  have hnnI := hmem binRecs checkSOutEndpointM0_ok a ha
  have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale +
      (cScale - a.2.1) * (26000 - a.2.2.2.2.1) : Int) : ℝ) / 10000000000 :=
    div_nonneg (by exact_mod_cast hnnI) (by norm_num)
  have hpr := binRec_props ha
  have hgap : (0 : ℝ) ≤ (26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000 :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hpr.2.2.2.2.1) (by norm_num))
  have hmul := mul_le_mul_of_nonneg_right (show 1 - (a.2.1 : ℝ) / 10000 ≤ 1 - ci by linarith only [hhi]) hgap
  have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
  push_cast at hnn; rw [hcs] at hnn
  have hrew : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 + (10000 - (a.2.1 : ℝ)) * (26000 - (a.2.2.2.2.1 : ℝ))) / 10000000000 =
      ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
      (1 - (a.2.1 : ℝ) / 10000) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by ring
  rw [hrew] at hnn
  linarith only [hnn, hphi, hmul]

private lemma sOutEndpoint_m1_sound {a b : BinRec} (ha : a ∈ binRecs) (hb : b ∈ binRecs)
    {ci cb : ℝ} (hloa : (a.1 : ℝ) / 10000 ≤ ci) (hhia : ci ≤ (a.2.1 : ℝ) / 10000)
    (hlob : (b.1 : ℝ) / 10000 ≤ cb) (hhib : cb ≤ (b.2.1 : ℝ) / 10000)
    (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 ci) (hlt1 : ci + cb < 1) :
    0 ≤ phi0 ci - (muInt : ℝ) / 1000000 +
        cb * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
        (1 - (ci + cb)) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
  have hrow := List.all_eq_true.mp checkSOutEndpointM2_ok a ha
  have hpair := List.all_eq_true.mp hrow b hb
  have hab_lt : a.1 + b.1 < cScale := by
    have : ((a.1 + b.1 : Int) : ℝ) < (cScale : ℝ) := by
      have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
      push_cast; rw [hcs]; linarith only [hloa, hlob, hlt1]
    exact_mod_cast this
  simp only [hab_lt, ↓reduceIte, isNN_iff] at hpair
  have hm2_le : minSOutTerm (cScale - a.1 - b.1) binRecs ≤ 0 := minSOutTerm_le_zero _ _
  have hnnI : 0 ≤ (a.2.2.2.1 - muInt) * cScale + (cScale - a.2.1) * (26000 - a.2.2.2.2.1) +
      (b.2.2.2.2.2 - 26000 * b.2.1) := by omega
  have hprA := binRec_props ha
  have hprB := binRec_props hb
  have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + (cScale - a.2.1) * (26000 - a.2.2.2.2.1) +
      (b.2.2.2.2.2 - 26000 * b.2.1) : Int) : ℝ) / 10000000000 :=
    div_nonneg (by exact_mod_cast hnnI) (by norm_num)
  have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
  have hlrb : (b.2.2.2.2.2 : ℝ) = (b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) := by exact_mod_cast hprB.2.2.2.2.2.1
  push_cast at hnn; rw [hcs, hlrb] at hnn
  have hgap : (0 : ℝ) ≤ (26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000 :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hprA.2.2.2.2.1) (by norm_num))
  have hmulA := mul_le_mul_of_nonneg_right (show 1 - (a.2.1 : ℝ) / 10000 ≤ 1 - ci by linarith only [hhia]) hgap
  have hmulB1 := mul_le_mul_of_nonneg_right hlob
    (div_nonneg (show (0 : ℝ) ≤ (b.2.2.2.2.1 : ℝ) by exact_mod_cast hprB.2.2.2.1) (by norm_num : (0 : ℝ) ≤ 1000000))
  have hmulB2 := mul_le_mul_of_nonneg_right hhib (by norm_num : (0 : ℝ) ≤ 26000 / 1000000)
  have hrew : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 + (10000 - (a.2.1 : ℝ)) * (26000 - (a.2.2.2.2.1 : ℝ)) +
      ((b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) - 26000 * (b.2.1 : ℝ))) / 10000000000 =
      ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
      (1 - (a.2.1 : ℝ) / 10000) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
      (((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) - ((b.2.1 : ℝ) / 10000) * ((26000 : ℝ) / 1000000)) := by ring
  have hgoal_rew : cb * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
      (1 - (ci + cb)) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) =
      (1 - ci) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
      (cb * ((b.2.2.2.2.1 : ℝ) / 1000000) - cb * ((26000 : ℝ) / 1000000)) := by ring
  rw [hrew] at hnn; rw [add_assoc, hgoal_rew]
  linarith only [hnn, hphi, hmulA, hmulB1, hmulB2]

private lemma sOutEndpoint_m2_sound {a b c : BinRec}
    (ha : a ∈ binRecs) (hb : b ∈ binRecs) (hc : c ∈ binRecs)
    {ci cb cc : ℝ} (hloa : (a.1 : ℝ) / 10000 ≤ ci) (hhia : ci ≤ (a.2.1 : ℝ) / 10000)
    (hlob : (b.1 : ℝ) / 10000 ≤ cb) (hhib : cb ≤ (b.2.1 : ℝ) / 10000)
    (hloc : (c.1 : ℝ) / 10000 ≤ cc) (hhic : cc ≤ (c.2.1 : ℝ) / 10000)
    (hphi : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 ci) (hlt1 : ci + cb + cc < 1) :
    0 ≤ phi0 ci - (muInt : ℝ) / 1000000 +
        (cb * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
         cc * ((c.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000)) +
        (1 - (ci + cb + cc)) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) := by
  have hrow := List.all_eq_true.mp checkSOutEndpointM2_ok a ha
  have hpair := List.all_eq_true.mp hrow b hb
  have hprA := binRec_props ha
  have hprB := binRec_props hb
  have hprC := binRec_props hc
  have hcs : (cScale : ℝ) = 10000 := by norm_num [cScale]
  have habc_lt : a.1 + b.1 + c.1 < cScale := by
    have : ((a.1 + b.1 + c.1 : Int) : ℝ) < (cScale : ℝ) := by
      push_cast; rw [hcs]; linarith only [hloa, hlob, hloc, hlt1]
    exact_mod_cast this
  have hab_lt : a.1 + b.1 < cScale := by omega
  simp only [hab_lt, ↓reduceIte, isNN_iff] at hpair
  have hm2_le : minSOutTerm (cScale - a.1 - b.1) binRecs ≤ c.2.2.2.2.2 - 26000 * c.2.1 :=
    minSOutTerm_le hc (by omega)
  have hnnI : 0 ≤ (a.2.2.2.1 - muInt) * cScale + (cScale - a.2.1) * (26000 - a.2.2.2.2.1) +
      (b.2.2.2.2.2 - 26000 * b.2.1) + (c.2.2.2.2.2 - 26000 * c.2.1) := by omega
  have hnn : (0 : ℝ) ≤ (((a.2.2.2.1 - muInt) * cScale + (cScale - a.2.1) * (26000 - a.2.2.2.2.1) +
      (b.2.2.2.2.2 - 26000 * b.2.1) + (c.2.2.2.2.2 - 26000 * c.2.1) : Int) : ℝ) / 10000000000 :=
    div_nonneg (by exact_mod_cast hnnI) (by norm_num)
  have hlrb : (b.2.2.2.2.2 : ℝ) = (b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) := by exact_mod_cast hprB.2.2.2.2.2.1
  have hlrc : (c.2.2.2.2.2 : ℝ) = (c.1 : ℝ) * (c.2.2.2.2.1 : ℝ) := by exact_mod_cast hprC.2.2.2.2.2.1
  push_cast at hnn; rw [hcs, hlrb, hlrc] at hnn
  have hgap : (0 : ℝ) ≤ (26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000 :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hprA.2.2.2.2.1) (by norm_num))
  have hmulA := mul_le_mul_of_nonneg_right (show 1 - (a.2.1 : ℝ) / 10000 ≤ 1 - ci by linarith only [hhia]) hgap
  have hmulB1 := mul_le_mul_of_nonneg_right hlob
    (div_nonneg (show (0 : ℝ) ≤ (b.2.2.2.2.1 : ℝ) by exact_mod_cast hprB.2.2.2.1) (by norm_num : (0 : ℝ) ≤ 1000000))
  have hmulB2 := mul_le_mul_of_nonneg_right hhib (by norm_num : (0 : ℝ) ≤ 26000 / 1000000)
  have hmulC1 := mul_le_mul_of_nonneg_right hloc
    (div_nonneg (show (0 : ℝ) ≤ (c.2.2.2.2.1 : ℝ) by exact_mod_cast hprC.2.2.2.1) (by norm_num : (0 : ℝ) ≤ 1000000))
  have hmulC2 := mul_le_mul_of_nonneg_right hhic (by norm_num : (0 : ℝ) ≤ 26000 / 1000000)
  have hrew : (((a.2.2.2.1 : ℝ) - (muInt : ℝ)) * 10000 + (10000 - (a.2.1 : ℝ)) * (26000 - (a.2.2.2.2.1 : ℝ)) +
      ((b.1 : ℝ) * (b.2.2.2.2.1 : ℝ) - 26000 * (b.2.1 : ℝ)) +
      ((c.1 : ℝ) * (c.2.2.2.2.1 : ℝ) - 26000 * (c.2.1 : ℝ))) / 10000000000 =
      ((a.2.2.2.1 : ℝ) / 1000000 - (muInt : ℝ) / 1000000) +
      (1 - (a.2.1 : ℝ) / 10000) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
      (((b.1 : ℝ) / 10000) * ((b.2.2.2.2.1 : ℝ) / 1000000) - ((b.2.1 : ℝ) / 10000) * ((26000 : ℝ) / 1000000)) +
      (((c.1 : ℝ) / 10000) * ((c.2.2.2.2.1 : ℝ) / 1000000) - ((c.2.1 : ℝ) / 10000) * ((26000 : ℝ) / 1000000)) := by ring
  have hgoal_rew : (cb * ((b.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
      cc * ((c.2.2.2.2.1 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000)) +
      (1 - (ci + cb + cc)) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) =
      (1 - ci) * ((26000 : ℝ) / 1000000 - (a.2.2.2.2.1 : ℝ) / 1000000) +
      (cb * ((b.2.2.2.2.1 : ℝ) / 1000000) - cb * ((26000 : ℝ) / 1000000)) +
      (cc * ((c.2.2.2.2.1 : ℝ) / 1000000) - cc * ((26000 : ℝ) / 1000000)) := by ring
  rw [hrew] at hnn; rw [add_assoc, hgoal_rew]
  linarith only [hnn, hphi, hmulA, hmulB1, hmulB2, hmulC1, hmulC2]

private lemma node_s_out_collapse_v2 {phi μ kout kin cap ri ci sIn sOut rInSum q : ℝ}
    (hri_le : ri ≤ cap) (hsOut : 0 ≤ sOut)
    (h0 : 0 ≤ phi - μ + (if ci + sIn ≤ 1 then kout * (1 - (ci + sIn)) else kin * ((ci + sIn) - 1)) +
          (rInSum - ri * sIn))
    (h1 : ci + sIn < 1 → 0 ≤ phi - μ + (rInSum - ri * sIn) + (1 - (ci + sIn)) * (cap - ri))
    (hq_nn : 0 ≤ q)
    (hq_le : ci + sIn + sOut ≤ 1 → kout * (1 - (ci + sIn + sOut)) ≤ q)
    (hq_ge : 1 ≤ ci + sIn → kin * ((ci + sIn) - 1) ≤ q) :
    0 ≤ phi - μ + q + (rInSum - ri * sIn) + sOut * (cap - ri) := by
  have hgap : 0 ≤ cap - ri := sub_nonneg.mpr hri_le
  by_cases hsum : ci + sIn + sOut ≤ 1
  · have hq := hq_le hsum
    have hsum0 : ci + sIn ≤ 1 := by linarith only [hsum, hsOut]
    simp only [hsum0, ↓reduceIte] at h0
    rcases eq_or_lt_of_le hsum0 with heq | hlt
    · have hs0 : sOut = 0 := by linarith only [heq, hsum, hsOut]
      rw [hs0] at hq ⊢; linarith only [h0, hq]
    · set d : ℝ := 1 - (ci + sIn)
      have hs_le : sOut ≤ d := by linarith only [hsum]
      have hring2 : kout * (1 - (ci + sIn + sOut)) + sOut * (cap - ri) =
          kout * d + sOut * (cap - ri - kout) := by dsimp only [d]; ring
      by_cases hslope : 0 ≤ cap - ri - kout
      · have : 0 ≤ sOut * (cap - ri - kout) := mul_nonneg hsOut hslope
        linarith only [h0, hq, hring2, this]
      · have h1' : d * (cap - ri - kout) ≤ sOut * (cap - ri - kout) :=
          mul_le_mul_of_nonpos_right hs_le (le_of_not_ge hslope)
        have hring3 : kout * d + d * (cap - ri - kout) = d * (cap - ri) := by ring
        have hend := h1 hlt
        linarith only [hend, h1', hq, hring2, hring3]
  · by_cases hlt : ci + sIn < 1
    · have hend := h1 hlt
      have hs_ge : 1 - (ci + sIn) ≤ sOut := by linarith only [hsum]
      have hmul : (1 - (ci + sIn)) * (cap - ri) ≤ sOut * (cap - ri) :=
        mul_le_mul_of_nonneg_right hs_ge hgap
      linarith only [hend, hmul, hq_nn]
    · push Not at hlt
      have hout_nn : 0 ≤ sOut * (cap - ri) := mul_nonneg hsOut hgap
      rcases eq_or_lt_of_le hlt with heq | hgt
      · have hle0 : ci + sIn ≤ 1 := heq.symm.le
        simp only [hle0, ↓reduceIte] at h0
        rw [← heq] at h0
        linarith only [h0, hq_nn, hout_nn]
      · have hnle : ¬(ci + sIn ≤ 1) := not_le.mpr hgt
        simp only [hnle, ↓reduceIte] at h0
        have hq := hq_ge hlt
        linarith only [h0, hq, hout_nn]


@[expose] noncomputable def b4PairV (c₁ c₂ ρ : ℝ) : ℝ :=
  c2pt (Real.log (10 / 3)) * ρ ^ 2 *
    ∫ x : ℝ, (∫ y : ℝ, (b4Clamped c₁ x - b4Clamped c₂ (ρ * x + Real.sqrt (1 - ρ ^ 2) * y)) ^ 2 *
      stdGaussPdf y) * stdGaussPdf x

lemma b4PairV_nonneg (c₁ c₂ ρ : ℝ) : 0 ≤ b4PairV c₁ c₂ ρ := by
  unfold b4PairV
  have hc2 : 0 ≤ c2pt (Real.log (10 / 3)) := le_trans (by norm_num) c2pt_log_ten_thirds_ge
  refine mul_nonneg (mul_nonneg hc2 (sq_nonneg ρ)) ?_
  refine integral_nonneg fun x => mul_nonneg ?_ (stdGaussPdf_pos x).le
  exact integral_nonneg fun y => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos y).le

theorem parseval_frame_b4_entropy_bound {k n : ℕ} (hn : 1 ≤ n)
    {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (hc : ∀ i, 0 < c i) :
    let D : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i * c j * b4PairV (c i) (c j) (u i ⬝ᵥ u j)
    (n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ))) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n, c i * Real.log (c i)) + D := by
  classical
  intro D
  have hc_le1 : ∀ i, c i ≤ 1 := hP.c_le_one
  have hrho_sq_le1 : ∀ i j : Fin n, (u i ⬝ᵥ u j) ^ 2 ≤ 1 := fun i j => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u i) (u j)
    have hi : ∑ a : Fin k, u i a ^ 2 = 1 := hP.u_norm_sq i
    have hj : ∑ a : Fin k, u j a ^ 2 = 1 := hP.u_norm_sq j
    rw [hi, hj, mul_one] at hcs
    exact hcs
  have hrho_self : ∀ i : Fin n, u i ⬝ᵥ u i = 1 := fun i => by
    simpa [dotProduct, sq] using hP.u_norm_sq i
  have hparseval_row : ∀ i : Fin n, ∑ j : Fin n, c j * (u i ⬝ᵥ u j) ^ 2 = 1 := fun i => by
    have h1 : star (u i) ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (u i) = 1 := by
      simpa [dotProduct, sq] using hP.u_norm_sq i
    rw [← h1, ← hP.resolution]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm : u j ⬝ᵥ u i = u i ⬝ᵥ u j := dotProduct_comm _ _
    rw [hcomm, sq]; rfl
  let inCore : Fin n → Prop := fun i => (2890 : ℝ) / 10000 ≤ c i ∧ c i ≤ (4780 : ℝ) / 10000
  let binOf : ∀ i : Fin n, inCore i → BinRec := fun i hi => (binRecs_covers hi.1 hi.2).choose
  have hbinOf_spec : ∀ (i : Fin n) (hi : inCore i),
      binOf i hi ∈ binRecs ∧ ((binOf i hi).1 : ℝ) / 10000 ≤ c i ∧ c i ≤ ((binOf i hi).2.1 : ℝ) / 10000 :=
    fun i hi => (binRecs_covers hi.1 hi.2).choose_spec
  let r : Fin n → ℝ := fun i =>
    if hi : inCore i then ((binOf i hi).2.2.2.2.1 : ℝ) / 1000000 else (26000 : ℝ) / 1000000
  have hr_nn : ∀ i : Fin n, 0 ≤ r i := fun i => by
    dsimp only [r]; split_ifs with hi
    · exact div_nonneg (by exact_mod_cast (binRec_props (hbinOf_spec i hi).1).2.2.2.1) (by norm_num)
    · norm_num
  let adj : Fin n → Fin n → Bool := fun i j => decide ((3 / 4 : ℝ) < (u i ⬝ᵥ u j) ^ 2)
  have hadj_symm : ∀ i j : Fin n, adj i j = adj j i := fun i j => by
    dsimp only [adj]; rw [dotProduct_comm]
  have hadj_self : ∀ i : Fin n, adj i i = true := fun i => by
    dsimp only [adj]; rw [hrho_self i]; norm_num
  let q : Fin n → ℝ := fun i => ∑ j : Fin n, c j * b4PairV (c i) (c j) (u i ⬝ᵥ u j)
  have hD_eq : ∑ i : Fin n, c i * q i ≤ 2 * D := by
    have : ∑ i : Fin n, c i * q i = 2 * D := by
      dsimp only [D, q]
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i * c j * b4PairV (c i) (c j) (u i ⬝ᵥ u j)) =
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * b4PairV (c i) (c j) (u i ⬝ᵥ u j) by ring]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact le_of_eq this
  have hnode : ∀ i : Fin n,
      0 ≤ phi0 (c i) - (394 : ℝ) / 100000 + q i +
          ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0) := by
    intro i
    have hq_nn : 0 ≤ q i := Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (b4PairV_nonneg _ _ _)
    set N_all : Finset (Fin n) := Finset.univ.filter fun j => adj i j = true
    set N_other : Finset (Fin n) := N_all.erase i
    have hi_in_N : i ∈ N_all := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj_self i⟩
    have htr_eq : ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0) =
        ∑ j ∈ N_other, c j * (r j - r i) := by
      rw [← Finset.sum_filter]
      change ∑ j ∈ N_all, c j * (r j - r i) = ∑ j ∈ N_all.erase i, c j * (r j - r i)
      rw [← Finset.add_sum_erase N_all (fun j => c j * (r j - r i)) hi_in_N]
      ring
    rw [htr_eq]
    by_cases hi : inCore i
    ·
      set a := binOf i hi
      obtain ⟨ha_mem, ha_lo, ha_hi⟩ := hbinOf_spec i hi
      have hprA := binRec_props ha_mem
      have hphi_a : (a.2.2.2.1 : ℝ) / 1000000 ≤ phi0 (c i) := phi0_bin_sound ha_mem ha_lo ha_hi
      have hri_eq : r i = (a.2.2.2.2.1 : ℝ) / 1000000 := dite_eq_left hi
      set N_in : Finset (Fin n) := N_other.filter fun j => inCore j
      set N_out : Finset (Fin n) := N_other.filter fun j => ¬inCore j
      set sIn : ℝ := ∑ j ∈ N_in, c j
      set sOut : ℝ := ∑ j ∈ N_out, c j
      have hsOut_nn : 0 ≤ sOut := Finset.sum_nonneg fun j _ => (hc j).le
      have hsplit_tr : ∑ j ∈ N_other, c j * (r j - r i) =
          ((∑ j ∈ N_in, c j * r j) - r i * sIn) + sOut * ((26000 : ℝ) / 1000000 - r i) := by
        rw [← Finset.sum_filter_add_sum_filter_not N_other (fun j => inCore j)]
        have h1 : ∑ j ∈ N_in, c j * (r j - r i) = (∑ j ∈ N_in, c j * r j) - r i * sIn := by
          dsimp only [sIn]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j ∈ N_out, c j * (r j - r i) = sOut * ((26000 : ℝ) / 1000000 - r i) := by
          dsimp only [sOut]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hnout : ¬inCore j := (Finset.mem_filter.mp hj).2
          have hrj : r j = (26000 : ℝ) / 1000000 := dite_eq_right hnout
          rw [hrj]
        rw [h1, h2]
      rw [hsplit_tr]
      let bOf : Fin n → BinRec := fun j => if hj : inCore j then binOf j hj else a
      have hbOf_mem : ∀ j ∈ N_in, bOf j ∈ binRecs := fun j hj => by
        have hcJ : inCore j := (Finset.mem_filter.mp hj).2
        dsimp only [bOf]; rw [dite_eq_left hcJ]; exact (hbinOf_spec j hcJ).1
      have hbOf_lo : ∀ j ∈ N_in, ((bOf j).1 : ℝ) / 10000 ≤ c j := fun j hj => by
        have hcJ : inCore j := (Finset.mem_filter.mp hj).2
        dsimp only [bOf]; rw [dite_eq_left hcJ]; exact (hbinOf_spec j hcJ).2.1
      have hbOf_hi : ∀ j ∈ N_in, c j ≤ ((bOf j).2.1 : ℝ) / 10000 := fun j hj => by
        have hcJ : inCore j := (Finset.mem_filter.mp hj).2
        dsimp only [bOf]; rw [dite_eq_left hcJ]; exact (hbinOf_spec j hcJ).2.2
      have hbOf_r : ∀ j ∈ N_in, r j = ((bOf j).2.2.2.2.1 : ℝ) / 1000000 := fun j hj => by
        have hcJ : inCore j := (Finset.mem_filter.mp hj).2
        dsimp only [r, bOf]; rw [dite_eq_left hcJ, dite_eq_left hcJ]
      set allM : Bool := a.2.2.1 && N_in.toList.all (fun j => (bOf j).2.2.1)
      set koutI : Int := if a.2.2.1 then koutM else koutO
      set kinI : Int := if allM then kinM else kinO
      set kout : ℝ := (koutI : ℝ) / 1000000
      set kin : ℝ := (kinI : ℝ) / 1000000
      have hkout_nn : 0 ≤ kout := by dsimp only [kout, koutI]; split_ifs <;> norm_num [koutM, koutO]
      have hkin_nn : 0 ≤ kin := by dsimp only [kin, kinI]; split_ifs <;> norm_num [kinM, kinO]
      have hq_le : c i + sIn + sOut ≤ 1 → kout * (1 - (c i + sIn + sOut)) ≤ q i := by
        intro hsum_le
        have hS_eq : ∑ j ∈ N_all, c j = c i + sIn + sOut := by
          rw [← Finset.add_sum_erase N_all c hi_in_N]
          change c i + ∑ j ∈ N_other, c j = c i + sIn + sOut
          rw [← Finset.sum_filter_add_sum_filter_not N_other (fun j => inCore j)]
          dsimp only [sIn, sOut]; ring
        have hcomp_ge : 1 - (c i + sIn + sOut) ≤ ∑ j ∈ N_allᶜ, c j * (u i ⬝ᵥ u j) ^ 2 := by
          have hsp := Finset.sum_add_sum_compl N_all (fun j => c j * (u i ⬝ᵥ u j) ^ 2)
          rw [hparseval_row i] at hsp
          have hN_le : ∑ j ∈ N_all, c j * (u i ⬝ᵥ u j) ^ 2 ≤ ∑ j ∈ N_all, c j :=
            Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hc j).le (hrho_sq_le1 i j)
          linarith only [hsp, hN_le, hS_eq]
        have hq_comp : ∑ j ∈ N_allᶜ, kout * (c j * (u i ⬝ᵥ u j) ^ 2) ≤ q i := by
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N_allᶜ) fun j _ _ =>
              mul_nonneg (hc j).le (b4PairV_nonneg _ _ _))
          have hnot_adj : (u i ⬝ᵥ u j) ^ 2 ≤ 3 / 4 := by
            have hnm : j ∉ N_all := Finset.mem_compl.mp hj
            simp only [N_all, Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq] at hnm
            exact le_of_not_gt hnm
          have h2t := b4_two_tier_pair_lb (hc i) (hc_le1 i) (hc j) (hc_le1 j) (hrho_sq_le1 i j)
          have hV : kout * (u i ⬝ᵥ u j) ^ 2 ≤ b4PairV (c i) (c j) (u i ⬝ᵥ u j) := by
            dsimp only [kout, koutI]
            by_cases hM : a.2.2.1 = true
            · simp only [hM, ↓reduceIte, koutM]
              have hMa := hprA.2.2.2.2.2.2 hM
              have hcM : (3300 : ℝ) / 10000 ≤ c i ∧ c i ≤ (4100 : ℝ) / 10000 :=
                ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hMa.1) (by norm_num)).trans ha_lo,
                 ha_hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hMa.2) (by norm_num))⟩
              simpa [b4PairV] using h2t.2.1 hcM hnot_adj
            · simp only [hM, koutO]
              simpa [b4PairV] using h2t.2.2.2 hi hnot_adj
          have := mul_le_mul_of_nonneg_left hV (hc j).le
          linarith only [this]
        rw [← Finset.mul_sum] at hq_comp
        exact (mul_le_mul_of_nonneg_left hcomp_ge hkout_nn).trans hq_comp
      have hq_ge : 1 ≤ c i + sIn → kin * ((c i + sIn) - 1) ≤ q i := by
        intro hsum_ge
        have hAin_ge : c i + sIn - 1 ≤ ∑ j ∈ N_in, c j * (1 - (u i ⬝ᵥ u j) ^ 2) := by
          have h1 : ∑ j ∈ N_in, c j * (u i ⬝ᵥ u j) ^ 2 ≤ 1 - c i := by
            have hsub : insert i N_in ⊆ Finset.univ := Finset.subset_univ _
            have hi_nin : i ∉ N_in := fun hm => (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
              mul_nonneg (hc j).le (sq_nonneg (u i ⬝ᵥ u j))
            rw [hparseval_row i, Finset.sum_insert hi_nin, hrho_self i, one_pow, mul_one] at hle
            linarith only [hle]
          have heq : ∑ j ∈ N_in, c j * (1 - (u i ⬝ᵥ u j) ^ 2) = sIn - ∑ j ∈ N_in, c j * (u i ⬝ᵥ u j) ^ 2 := by
            dsimp only [sIn]; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          linarith only [heq, h1]
        have hq_in : ∑ j ∈ N_in, kin * (c j * (1 - (u i ⬝ᵥ u j) ^ 2)) ≤ q i := by
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N_in) fun j _ _ =>
              mul_nonneg (hc j).le (b4PairV_nonneg _ _ _))
          have hadj_j : (3 / 4 : ℝ) < (u i ⬝ᵥ u j) ^ 2 := by
            have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2
            simp only [N_all, Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq] at h1
            exact h1
          have hcore_j : inCore j := (Finset.mem_filter.mp hj).2
          have h2t := b4_two_tier_pair_lb (hc i) (hc_le1 i) (hc j) (hc_le1 j) (hrho_sq_le1 i j)
          have hV : kin * (1 - (u i ⬝ᵥ u j) ^ 2) ≤ b4PairV (c i) (c j) (u i ⬝ᵥ u j) := by
            dsimp only [kin, kinI]
            by_cases hM : allM = true
            · simp only [hM, ↓reduceIte, kinM]
              dsimp only [allM] at hM
              simp only [Bool.and_eq_true, List.all_eq_true, Finset.mem_toList] at hM
              have hMa := hprA.2.2.2.2.2.2 hM.1
              have hMb := (binRec_props (hbOf_mem j hj)).2.2.2.2.2.2 (hM.2 j hj)
              have hc1M : (3300 : ℝ) / 10000 ≤ c i ∧ c i ≤ (4100 : ℝ) / 10000 :=
                ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hMa.1) (by norm_num)).trans ha_lo,
                 ha_hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hMa.2) (by norm_num))⟩
              have hc2M : (3300 : ℝ) / 10000 ≤ c j ∧ c j ≤ (4100 : ℝ) / 10000 :=
                ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hMb.1) (by norm_num)).trans (hbOf_lo j hj),
                 (hbOf_hi j hj).trans (div_le_div_of_nonneg_right (by exact_mod_cast hMb.2) (by norm_num))⟩
              simpa [b4PairV] using h2t.1 hc1M hc2M hadj_j
            · simp only [hM, kinO]
              simpa [b4PairV] using h2t.2.2.1 hi hcore_j hadj_j
          have := mul_le_mul_of_nonneg_left hV (hc j).le
          linarith only [this]
        rw [← Finset.mul_sum] at hq_in
        exact (mul_le_mul_of_nonneg_left hAin_ge hkin_nn).trans hq_in
      have hri_le_cap : r i ≤ (26000 : ℝ) / 1000000 := by
        rw [hri_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hprA.2.2.2.2.1) (by norm_num)
      have hmu_eq : (394 : ℝ) / 100000 = (muInt : ℝ) / 1000000 := by unfold muInt; norm_num
      rw [hmu_eq, ← add_assoc]
      refine node_s_out_collapse_v2 (kout := kout) (kin := kin) (cap := (26000 : ℝ) / 1000000)
        hri_le_cap hsOut_nn ?_ ?_ hq_nn hq_le hq_ge
      ·
        rcases hm : N_in.card with _ | _ | _ | _ | _ | m5
        ·
          have hE : N_in = ∅ := Finset.card_eq_zero.mp hm
          have hsIn0 : sIn = 0 := by dsimp only [sIn]; rw [hE]; simp
          have hallM_eq : allM = a.2.2.1 := by dsimp only [allM]; rw [hE]; simp
          have h0 := node_m0_sound ha_mem ha_lo ha_hi hphi_a (q := if c i ≤ 1 then kout * (1 - c i) else kin * (c i - 1))
            (by dsimp only [kout, koutI, kin, kinI]; rw [hallM_eq])
          rw [hE, hsIn0]; simp only [Finset.sum_empty, add_zero, mul_zero, sub_zero]; exact h0
        ·
          obtain ⟨j1, hj1_eq⟩ := Finset.card_eq_one.mp hm
          have hj1 : j1 ∈ N_in := by rw [hj1_eq]; exact Finset.mem_singleton_self j1
          have hpr1 := binRec_props (hbOf_mem j1 hj1)
          have hsIn1 : sIn = c j1 := by dsimp only [sIn]; rw [hj1_eq, Finset.sum_singleton]
          have hallM_eq : allM = (a.2.2.1 && (bOf j1).2.2.1) := by
            dsimp only [allM]; rw [hj1_eq]; simp
          have h1 := node_m1_sound ha_mem (hbOf_mem j1 hj1) ha_lo ha_hi (hbOf_lo j1 hj1) (hbOf_hi j1 hj1)
            hphi_a (by exact_mod_cast hprA.2.2.2.1) (by exact_mod_cast hpr1.2.2.2.1)
            (by exact_mod_cast hpr1.2.2.2.2.2.1)
            (q := if c i + c j1 ≤ 1 then kout * (1 - (c i + c j1)) else kin * ((c i + c j1) - 1))
            (by dsimp only [kout, koutI, kin, kinI]; rw [hallM_eq])
          rw [hj1_eq, Finset.sum_singleton, hsIn1, hri_eq, hbOf_r j1 hj1]
          linarith only [h1]
        ·
          obtain ⟨j1, j2, hne12, hj12_eq⟩ := Finset.card_eq_two.mp hm
          have hj1 : j1 ∈ N_in := by rw [hj12_eq]; simp
          have hj2 : j2 ∈ N_in := by rw [hj12_eq]; simp
          have hpr1 := binRec_props (hbOf_mem j1 hj1)
          have hpr2 := binRec_props (hbOf_mem j2 hj2)
          have hsIn2 : sIn = c j1 + c j2 := by dsimp only [sIn]; rw [hj12_eq, Finset.sum_pair hne12]
          have hallM_eq : allM = (a.2.2.1 && (bOf j1).2.2.1 && (bOf j2).2.2.1) := by
            have hiff : N_in.toList.all (fun j => (bOf j).2.2.1) = ((bOf j1).2.2.1 && (bOf j2).2.2.1) := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true, Finset.mem_toList, hj12_eq, Finset.mem_insert,
                Finset.mem_singleton, Bool.and_eq_true]
              constructor
              · intro h; exact ⟨h j1 (Or.inl rfl), h j2 (Or.inr rfl)⟩
              · rintro ⟨h1, h2⟩ j (rfl | rfl) <;> assumption
            dsimp only [allM]; rw [hiff, Bool.and_assoc]
          have h2 := node_m2_sound ha_mem (hbOf_mem j1 hj1) (hbOf_mem j2 hj2)
            ha_lo ha_hi (hbOf_lo j1 hj1) (hbOf_hi j1 hj1) (hbOf_lo j2 hj2) (hbOf_hi j2 hj2)
            hphi_a (by exact_mod_cast hprA.2.2.2.1) (by exact_mod_cast hpr1.2.2.2.1) (by exact_mod_cast hpr2.2.2.2.1)
            (by exact_mod_cast hpr1.2.2.2.2.2.1) (by exact_mod_cast hpr2.2.2.2.2.2.1)
            (q := if c i + c j1 + c j2 ≤ 1 then kout * (1 - (c i + c j1 + c j2)) else kin * ((c i + c j1 + c j2) - 1))
            (by dsimp only [kout, koutI, kin, kinI]; rw [hallM_eq])
          rw [hj12_eq, Finset.sum_pair hne12, hsIn2, hri_eq, hbOf_r j1 hj1, hbOf_r j2 hj2]
          have hass : c i + (c j1 + c j2) = c i + c j1 + c j2 := by ring
          rw [hass]
          linarith only [h2]
        ·
          have hsIn_ge : (3 : ℝ) * (2890 / 10000) ≤ sIn := by
            calc (3 : ℝ) * (2890 / 10000) = ∑ _j ∈ N_in, ((2890 : ℝ) / 10000) := by
                  simp [Finset.sum_const, hm, nsmul_eq_mul]
              _ ≤ ∑ j ∈ N_in, c j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.1
          have hgt1 : ¬(c i + sIn ≤ 1) := by linarith only [hi.1, hsIn_ge]
          simp only [hgt1, ↓reduceIte]
          have h3 := node_m34_sound ha_mem (Or.inl hm) hbOf_mem hbOf_lo hbOf_hi hbOf_r ha_lo hphi_a (q := kin * (c i + sIn - 1)) le_rfl
          rw [hri_eq]
          have htr : ∑ j ∈ N_in, c j * (r j - (a.2.2.2.2.1 : ℝ) / 1000000) =
              (∑ j ∈ N_in, c j * r j) - ((a.2.2.2.2.1 : ℝ) / 1000000) * sIn := by
            dsimp only [sIn]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          linarith only [h3, htr]
        ·
          have hsIn_ge : (4 : ℝ) * (2890 / 10000) ≤ sIn := by
            calc (4 : ℝ) * (2890 / 10000) = ∑ _j ∈ N_in, ((2890 : ℝ) / 10000) := by
                  simp [Finset.sum_const, hm, nsmul_eq_mul]
              _ ≤ ∑ j ∈ N_in, c j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.1
          have hgt1 : ¬(c i + sIn ≤ 1) := by linarith only [hi.1, hsIn_ge]
          simp only [hgt1, ↓reduceIte]
          have h4 := node_m34_sound ha_mem (Or.inr hm) hbOf_mem hbOf_lo hbOf_hi hbOf_r ha_lo hphi_a (q := kin * (c i + sIn - 1)) le_rfl
          rw [hri_eq]
          have htr : ∑ j ∈ N_in, c j * (r j - (a.2.2.2.2.1 : ℝ) / 1000000) =
              (∑ j ∈ N_in, c j * r j) - ((a.2.2.2.2.1 : ℝ) / 1000000) * sIn := by
            dsimp only [sIn]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          linarith only [h4, htr]
        ·
          have hsIn_ge : ((m5 + 5 : ℕ) : ℝ) * (289 / 1000) ≤ sIn := by
            calc ((m5 + 5 : ℕ) : ℝ) * (289 / 1000) = ∑ _j ∈ N_in, ((289 : ℝ) / 1000) := by
                  rw [Finset.sum_const, hm, nsmul_eq_mul]
              _ ≤ ∑ j ∈ N_in, c j := Finset.sum_le_sum fun j hj => by linarith only [(Finset.mem_filter.mp hj).2.1]
          have hm5_r : (5 : ℝ) ≤ ((m5 + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m5 + 5)
          have hgt1 : ¬(c i + sIn ≤ 1) := by nlinarith only [hi.1, hsIn_ge, hm5_r]
          simp only [hgt1, ↓reduceIte]
          have hkin_ge : (57500 : ℝ) / 1000000 ≤ kin := by
            dsimp only [kin, kinI]; split_ifs <;> norm_num [kinM, kinO]
          have hrS_nn : 0 ≤ ∑ j ∈ N_in, c j * r j := Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (hr_nn j)
          have h5 := node_m5_sound (μ := (394 : ℝ) / 100000) (m := m5 + 5) (by omega)
            (phi0_nonneg (hc i)) (by linarith only [hi.1])
            hkin_ge hri_le_cap rfl rfl hsIn_ge hrS_nn
          rw [← hmu_eq]; exact h5
      ·
        intro hlt1
        have hcard_le2 : N_in.card ≤ 2 := by
          by_contra hgt2; push Not at hgt2
          have hsIn_ge : ((N_in.card : ℕ) : ℝ) * (2890 / 10000) ≤ sIn := by
            calc ((N_in.card : ℕ) : ℝ) * (2890 / 10000) = ∑ _j ∈ N_in, ((2890 : ℝ) / 10000) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ j ∈ N_in, c j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.1
          have h3 : (3 : ℝ) ≤ (N_in.card : ℝ) := by exact_mod_cast hgt2
          nlinarith only [hi.1, hsIn_ge, h3, hlt1]
        rcases hm : N_in.card with _ | _ | _ | _
        · have hE : N_in = ∅ := Finset.card_eq_zero.mp hm
          have hsIn0 : sIn = 0 := by dsimp only [sIn]; rw [hE]; simp
          rw [hE, hsIn0, hri_eq]; simp only [Finset.sum_empty, add_zero, mul_zero, sub_zero]
          exact sOutEndpoint_m0_sound ha_mem ha_hi hphi_a
        · obtain ⟨j1, hj1_eq⟩ := Finset.card_eq_one.mp hm
          have hj1 : j1 ∈ N_in := by rw [hj1_eq]; exact Finset.mem_singleton_self j1
          have hsIn1 : sIn = c j1 := by dsimp only [sIn]; rw [hj1_eq, Finset.sum_singleton]
          rw [hsIn1] at hlt1
          have hm1 := sOutEndpoint_m1_sound ha_mem (hbOf_mem j1 hj1) ha_lo ha_hi (hbOf_lo j1 hj1) (hbOf_hi j1 hj1) hphi_a hlt1
          rw [hj1_eq, Finset.sum_singleton, hsIn1, hri_eq, hbOf_r j1 hj1]
          linarith only [hm1]
        · obtain ⟨j1, j2, hne12, hj12_eq⟩ := Finset.card_eq_two.mp hm
          have hj1 : j1 ∈ N_in := by rw [hj12_eq]; simp
          have hj2 : j2 ∈ N_in := by rw [hj12_eq]; simp
          have hsIn2 : sIn = c j1 + c j2 := by dsimp only [sIn]; rw [hj12_eq, Finset.sum_pair hne12]
          rw [hsIn2] at hlt1
          have hm2 := sOutEndpoint_m2_sound ha_mem (hbOf_mem j1 hj1) (hbOf_mem j2 hj2)
            ha_lo ha_hi (hbOf_lo j1 hj1) (hbOf_hi j1 hj1) (hbOf_lo j2 hj2) (hbOf_hi j2 hj2)
            hphi_a (by linarith only [hlt1])
          rw [hj12_eq, Finset.sum_pair hne12, hsIn2, hri_eq, hbOf_r j1 hj1, hbOf_r j2 hj2]
          linarith only [hm2]
        · omega
    ·
      have hout : c i < (2890 : ℝ) / 10000 ∨ (4780 : ℝ) / 10000 < c i := by
        dsimp only [inCore] at hi; push Not at hi
        rcases lt_or_ge (c i) ((2890 : ℝ) / 10000) with h | h
        · exact Or.inl h
        · exact Or.inr (hi h)
      have hri_eq : r i = (26000 : ℝ) / 1000000 := dite_eq_right hi
      set sOther : ℝ := ∑ j ∈ N_other, c j
      have hs_le : sOther ≤ (4 / 3 : ℝ) * (1 - c i) := by
        have h1 : c i + (3 / 4 : ℝ) * sOther ≤ ∑ j ∈ N_all, c j * (u i ⬝ᵥ u j) ^ 2 := by
          rw [← Finset.add_sum_erase N_all (fun j => c j * (u i ⬝ᵥ u j) ^ 2) hi_in_N, hrho_self i, one_pow, mul_one]
          refine add_le_add le_rfl ?_
          dsimp only [sOther]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hgt : (3 / 4 : ℝ) < (u i ⬝ᵥ u j) ^ 2 := by
            have h2 := (Finset.mem_erase.mp hj).2
            simp only [N_all, Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq] at h2
            exact h2
          nlinarith only [hc j, hgt]
        have h2 : ∑ j ∈ N_all, c j * (u i ⬝ᵥ u j) ^ 2 ≤ 1 := by
          rw [← hparseval_row i]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N_all) fun j _ _ =>
            mul_nonneg (hc j).le (sq_nonneg _)
        linarith only [h1, h2]
      have htr_split : ∑ j ∈ N_other, c j * (r j - r i) = (∑ j ∈ N_other, c j * r j) - (26000 / 1000000 : ℝ) * sOther := by
        rw [hri_eq]; dsimp only [sOther]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [htr_split]
      exact node_outside_core_parseval (hc i) hout hs_le
        (Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (hr_nn j)) hq_nn
  exact frame_entropy_from_component_v2 hn adj hadj_symm c q r hc (parseval_frame_weight_sum hP) hD_eq hnode


theorem phiDet_ge_c2pt_pair_sum {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {a L : ℝ} (hL : 0 < L)
    {w : Fin n → ℝ} (hw : ∀ i, a ≤ w i ∧ w i ≤ a + L) :
    c2pt L * (1 / 2 : ℝ) *
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * (w i - w j) ^ 2) ≤
      phiDet c u (fun i => Real.exp (w i)) := by
  set M : Matrix (Fin k) (Fin k) ℝ := frameMat c u (fun i => Real.exp (w i))
  set A : Matrix (Fin k) (Fin k) ℝ := frameMat c u w
  have hM_pd : M.PosDef := frameMat_posDef hP fun i => Real.exp_pos (w i)
  have hM_herm : M.IsHermitian := hM_pd.isHermitian
  set Q : Matrix (Fin k) (Fin k) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hQ_star : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ_mul_star : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let e : Fin k → (Fin k → ℝ) := fun r => Qᵀ r
  have he_eq : ∀ r : Fin k, e r = ⇑(hM_herm.eigenvectorBasis r) :=
    fun r => hM_herm.eigenvectorUnitary_transpose_apply r
  have he_norm : ∀ r : Fin k, ∑ b : Fin k, (e r b) ^ 2 = 1 := fun r => by
    have h := congr_fun (congr_fun hQ_star r) r
    simpa [e, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h
  have he_parseval : ∀ v : Fin k → ℝ, ∑ r : Fin k, (e r ⬝ᵥ v) ^ 2 = ∑ b : Fin k, v b ^ 2 := fun v => by
    have h1 : ∑ r : Fin k, (e r ⬝ᵥ v) ^ 2 = (Qᵀ.mulVec v) ⬝ᵥ (Qᵀ.mulVec v) := by
      simp [e, Matrix.mulVec, dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, hQ_mul_star, Matrix.one_mulVec]
    simp [dotProduct, sq]
  let p : Fin k → Fin n → ℝ := fun r i => c i * (e r ⬝ᵥ u i) ^ 2
  have hp_nn : ∀ r i, 0 ≤ p r i := fun r i => mul_nonneg (hP.c_nonneg i) (sq_nonneg _)
  have hp_sum : ∀ r : Fin k, ∑ i : Fin n, p r i = 1 := fun r => by
    have h1 : star (e r) ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (e r) = 1 := by
      simpa [dotProduct, sq] using he_norm r
    rw [← h1, ← hP.resolution]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial, p]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : u i ⬝ᵥ e r = e r ⬝ᵥ u i := dotProduct_comm _ _
    rw [hcomm, sq]; rfl
  have hlam_eq : ∀ r : Fin k, hM_herm.eigenvalues r = ∑ i : Fin n, p r i * Real.exp (w i) := fun r => by
    have h1 := hM_herm.eigenvalues_eq r
    rw [← he_eq r] at h1
    change hM_herm.eigenvalues r = star (e r) ⬝ᵥ M.mulVec (e r) at h1
    rw [h1, frameMat_quad]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [p, dotProduct]; ring
  have hlam_pos : ∀ r : Fin k, 0 < hM_herm.eigenvalues r := fun r => by
    rw [hlam_eq r]
    have hne : ∃ i, 0 < p r i := by
      by_contra hall; push Not at hall
      have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hall i)
      linarith [hp_sum r]
    obtain ⟨i0, hi0⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp_nn r i) (Real.exp_pos _).le)
      ⟨i0, Finset.mem_univ i0, mul_pos hi0 (Real.exp_pos _)⟩
  have hper_r : ∀ r : Fin k,
      c2pt L * ((∑ i : Fin n, p r i * w i ^ 2) - (∑ i : Fin n, p r i * w i) ^ 2) ≤
        Real.log (hM_herm.eigenvalues r) - ∑ i : Fin n, p r i * w i := fun r => by
    have hsc := log_sum_exp_sub_mean_ge_c2pt_var (p r) (fun i => w i - a) L hL
      (hp_nn r) (hp_sum r) (fun i => ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩)
    have hmean_sh : ∑ i : Fin n, p r i * (w i - a) = (∑ i : Fin n, p r i * w i) - a := by
      have : ∀ i, p r i * (w i - a) = p r i * w i - a * p r i := fun i => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum r, mul_one]
    have hvar_eq : ∑ i : Fin n, p r i * ((w i - a) - ∑ j : Fin n, p r j * (w j - a)) ^ 2 =
        (∑ i : Fin n, p r i * w i ^ 2) - (∑ i : Fin n, p r i * w i) ^ 2 := by
      rw [hmean_sh]
      set m := ∑ j : Fin n, p r j * w j
      have : ∀ i, p r i * ((w i - a) - (m - a)) ^ 2 =
          p r i * w i ^ 2 - 2 * m * (p r i * w i) + m ^ 2 * p r i := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum r]
      dsimp only [m]; ring
    have hexp_sh : ∑ i : Fin n, p r i * Real.exp (w i - a) = Real.exp (-a) * hM_herm.eigenvalues r := by
      rw [hlam_eq r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hvar_eq, hexp_sh, hmean_sh, Real.log_mul (Real.exp_pos _).ne' (hlam_pos r).ne', Real.log_exp] at hsc
    linarith only [hsc]
  have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper_r r
  have hrhs_eq : ∑ r : Fin k, (Real.log (hM_herm.eigenvalues r) - ∑ i : Fin n, p r i * w i) =
      phiDet c u (fun i => Real.exp (w i)) := by
    rw [Finset.sum_sub_distrib]
    have hdet_log : ∑ r : Fin k, Real.log (hM_herm.eigenvalues r) = Real.log M.det := by
      have hd : M.det = ∏ r : Fin k, hM_herm.eigenvalues r := by
        simpa using hM_herm.det_eq_prod_eigenvalues
      rw [hd, Real.log_prod fun r _ => (hlam_pos r).ne']
    have hlin : ∑ r : Fin k, ∑ i : Fin n, p r i * w i = ∑ i : Fin n, c i * w i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ r : Fin k, p r i * w i = (c i * w i) * ∑ r : Fin k, (e r ⬝ᵥ u i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by dsimp only [p]; ring
      rw [this, he_parseval (u i), hP.u_norm_sq i, mul_one]
    unfold phiDet; simp_rw [Real.log_exp]; rw [hdet_log, hlin]
  have hquad_sum : ∑ r : Fin k, ∑ i : Fin n, p r i * w i ^ 2 = ∑ i : Fin n, c i * w i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ r : Fin k, p r i * w i ^ 2 = (c i * w i ^ 2) * ∑ r : Fin k, (e r ⬝ᵥ u i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by dsimp only [p]; ring
    rw [this, he_parseval (u i), hP.u_norm_sq i, mul_one]
  set B : Matrix (Fin k) (Fin k) ℝ := Qᵀ * A * Q
  have hB_diag : ∀ r : Fin k, B r r = ∑ i : Fin n, p r i * w i := fun r => by
    have h1 : B r r = star (e r) ⬝ᵥ A.mulVec (e r) := by
      dsimp only [B, e]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, star_trivial,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, frameMat_quad]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [p, dotProduct]; ring
  have hB_symm : Bᵀ = B := by
    have hA_symm : Aᵀ = A := by
      ext a b; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (frameMat_isHermitian c u w) a) b
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA_symm, Matrix.mul_assoc]
  have hdiag_le_tr : ∑ r : Fin k, (∑ i : Fin n, p r i * w i) ^ 2 ≤ (A * A).trace := by
    have h1 : ∑ r : Fin k, (∑ i : Fin n, p r i * w i) ^ 2 = ∑ r : Fin k, (B r r) ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [hB_diag r]
    have h2 : ∑ r : Fin k, (B r r) ^ 2 ≤ (B * B).trace := by
      rw [Matrix.trace]
      refine Finset.sum_le_sum fun r _ => ?_
      change (B r r) ^ 2 ≤ ∑ s : Fin k, B r s * B s r
      have hterm : ∀ s : Fin k, B r s * B s r = (B r s) ^ 2 := fun s => by
        have := congr_fun (congr_fun hB_symm s) r
        simp only [Matrix.transpose_apply] at this
        rw [← this, sq]
      simp_rw [hterm]
      exact Finset.single_le_sum (fun s _ => sq_nonneg (B r s)) (Finset.mem_univ r)
    have h3 : (B * B).trace = (A * A).trace := by
      dsimp only [B]
      calc (Qᵀ * A * Q * (Qᵀ * A * Q)).trace
          = (Qᵀ * (A * (Q * Qᵀ) * A * Q)).trace := by simp [Matrix.mul_assoc]
        _ = (Qᵀ * (A * A * Q)).trace := by rw [hQ_mul_star, Matrix.mul_one]
        _ = (A * A * Q * Qᵀ).trace := by rw [Matrix.trace_mul_comm]
        _ = (A * A * (Q * Qᵀ)).trace := by simp [Matrix.mul_assoc]
        _ = (A * A).trace := by rw [hQ_mul_star, Matrix.mul_one]
    linarith only [h1, h2, h3]
  have htrAA : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w i * w j := by
    dsimp only [A, frameMat]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htr : (Matrix.vecMulVec (u i) (u i) * Matrix.vecMulVec (u j) (u j)).trace =
        (u i ⬝ᵥ u j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, htr]
    simp only [smul_eq_mul]; ring
  have hcw2 : ∑ i : Fin n, c i * w i ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∑ j : Fin n, c j * (u i ⬝ᵥ u j) ^ 2 = 1 := by
      have h1 : star (u i) ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (u i) = 1 := by
        simpa [dotProduct, sq] using hP.u_norm_sq i
      rw [← h1, ← hP.resolution]
      simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        dotProduct_smul, smul_eq_mul, star_trivial]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_comm (u j) (u i), sq]; rfl
    calc c i * w i ^ 2 = (c i * w i ^ 2) * ∑ j : Fin n, c j * (u i ⬝ᵥ u j) ^ 2 := by rw [hrow, mul_one]
      _ = ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hpair_id : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * (w i - w j) ^ 2 =
      (∑ i : Fin n, c i * w i ^ 2) - (A * A).trace := by
    have hsym : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w j ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [dotProduct_comm]; ring
    have hexp : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * (w i - w j) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w i ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w i * w j) +
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 * w j ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hsym, ← hcw2, ← htrAA]; ring
  have hc2_nn : 0 ≤ c2pt L := by
    unfold c2pt
    refine div_nonneg ?_ (sq_nonneg L)
    linarith [Real.add_one_le_exp (-L)]
  have hlhs_eq : ∑ r : Fin k, c2pt L * ((∑ i : Fin n, p r i * w i ^ 2) - (∑ i : Fin n, p r i * w i) ^ 2) =
      c2pt L * ((∑ i : Fin n, c i * w i ^ 2) - ∑ r : Fin k, (∑ i : Fin n, p r i * w i) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hquad_sum]
  rw [hlhs_eq, hrhs_eq] at hsum_r
  have hstep := mul_le_mul_of_nonneg_left (show (∑ i : Fin n, c i * w i ^ 2) - (A * A).trace ≤
      (∑ i : Fin n, c i * w i ^ 2) - ∑ r : Fin k, (∑ i : Fin n, p r i * w i) ^ 2 by linarith only [hdiag_le_tr]) hc2_nn
  rw [mul_assoc, hpair_id]
  exact hstep.trans hsum_r

end ReverseBrunnMinkowskiLB
