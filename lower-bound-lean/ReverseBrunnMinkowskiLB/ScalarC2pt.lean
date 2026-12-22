module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Order.Compact
import ReverseBrunnMinkowskiLB.B4GridPairs2
import ReverseBrunnMinkowskiLB.B4GridPairs1
import ReverseBrunnMinkowskiLB.B4GridBins7
import ReverseBrunnMinkowskiLB.B4GridBins6


open scoped BigOperators
open Real Finset

public section

namespace ReverseBrunnMinkowskiLB

@[expose] noncomputable def c2pt (L : ℝ) : ℝ :=
  (L - 1 + Real.exp (-L)) / L ^ 2

theorem c2pt_def (L : ℝ) : c2pt L = (L - 1 + Real.exp (-L)) / L ^ 2 := rfl

private lemma two_plus_sub_two_minus_mul_exp_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 + x - (2 - x) * Real.exp x := by
  let f : ℝ → ℝ := fun t => 2 + t - (2 - t) * Real.exp t
  have hf_deriv : ∀ t, HasDerivAt f (1 - (1 - t) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (2 : ℝ)
    have h2 : HasDerivAt (fun s => (2 - s) * Real.exp s) ((1 - t) * Real.exp t) t := by
      have ha : HasDerivAt (fun s => 2 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
      have hb : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      convert ha.mul hb using 1
      ring
    exact h1.sub h2
  have haux : ∀ t : ℝ, 0 ≤ t → (1 - t) * Real.exp t ≤ 1 := by
    intro t ht
    by_cases h1 : 1 ≤ t
    · calc (1 - t) * Real.exp t ≤ 0 := by
            apply mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos t).le
        _ ≤ 1 := by norm_num
    · push Not at h1
      have : Real.exp t ≤ (1 - t)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos t) (by linarith)]
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-t)]
      calc (1 - t) * Real.exp t ≤ (1 - t) * (1 - t)⁻¹ :=
            mul_le_mul_of_nonneg_left this (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
  have hf_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ deriv f t := by
    intro t ht
    rw [(hf_deriv t).deriv]
    linarith [haux t ht]
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => hf_nonneg t (interior_subset ht))
  have h0 : f 0 = 0 := by simp [f]
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  rw [h0] at this; linarith

theorem c2pt_antitoneOn : AntitoneOn c2pt (Set.Ioi 0) := by
  have hnum_deriv : ∀ x : ℝ, HasDerivAt (fun t => t - 1 + Real.exp (-t)) (1 - Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      have hc : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-x) * -1) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      exact hc.congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    have hden : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((hnum_deriv x).div hden (pow_ne_zero 2 hx')).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt (interior_subset hx)
    have hden : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((hnum_deriv x).div hden (pow_ne_zero 2 hx')).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxp : 0 < x := interior_subset hx
    have hx' : x ≠ 0 := ne_of_gt hxp
    have hden : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd : HasDerivAt c2pt
        (((1 - Real.exp (-x)) * x ^ 2 - (x - 1 + Real.exp (-x)) * (2 * x)) / (x ^ 2) ^ 2) x :=
      (hnum_deriv x).div hden (pow_ne_zero 2 hx')
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hkey := two_plus_sub_two_minus_mul_exp_nonneg hxp.le
    have hmul : 0 ≤ (2 + x) * Real.exp (-x) - (2 - x) := by
      have he : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have := mul_le_mul_of_nonneg_right (show (2 - x) * Real.exp x ≤ 2 + x by linarith) he.le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
      linarith
    have hfac : (1 - Real.exp (-x)) * x ^ 2 - (x - 1 + Real.exp (-x)) * (2 * x) =
        -x * ((2 + x) * Real.exp (-x) - (2 - x)) := by ring
    rw [hfac]
    nlinarith

theorem two_point_c2pt {Δ q : ℝ} (hΔ : 0 < Δ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    c2pt Δ * q * (1 - q) * Δ ^ 2 ≤ Real.log (1 - q + q * Real.exp Δ) - q * Δ := by
  set a : ℝ := Real.exp Δ - 1 with ha_def
  have ha_pos : 0 < a := by
    rw [ha_def]; linarith [Real.one_lt_exp_iff.mpr hΔ]
  set c : ℝ := c2pt Δ * Δ ^ 2 with hc_def
  have hc_eq : c = Δ - 1 + Real.exp (-Δ) := by
    rw [hc_def, c2pt_def, div_mul_cancel₀ _ (pow_ne_zero 2 hΔ.ne')]
  let φ : ℝ → ℝ := fun t => Real.log (1 + t * a) - t * Δ - c * t * (1 - t)
  let φ' : ℝ → ℝ := fun t => a / (1 + t * a) - Δ - c * (1 - 2 * t)
  let φ'' : ℝ → ℝ := fun t => -a ^ 2 / (1 + t * a) ^ 2 + 2 * c
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + t * a := by
    intro t ht; nlinarith [ht.1]
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hd : 1 + t * a ≠ 0 := (hden_pos t ht).ne'
    have h1 : HasDerivAt (fun s => Real.log (1 + s * a)) (a / (1 + t * a)) t := by
      have hi : HasDerivAt (fun s => 1 + s * a) a t := by
        simpa using ((hasDerivAt_id t).mul_const a).const_add (1 : ℝ)
      simpa using hi.log hd
    have h2 : HasDerivAt (fun s => s * Δ) Δ t := by
      simpa using (hasDerivAt_id t).mul_const Δ
    have h3 : HasDerivAt (fun s => c * s * (1 - s)) (c * (1 - 2 * t)) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hmul : HasDerivAt (fun s => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      convert hmul.mul hsub using 1
      ring
    exact (h1.sub h2).sub h3
  have hφ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have hd : 1 + t * a ≠ 0 := (hden_pos t ht).ne'
    have h1 : HasDerivAt (fun s => a / (1 + s * a)) (-a ^ 2 / (1 + t * a) ^ 2) t := by
      have hi : HasDerivAt (fun s => 1 + s * a) a t := by
        simpa using ((hasDerivAt_id t).mul_const a).const_add (1 : ℝ)
      convert (hasDerivAt_const t a).div hi hd using 1
      ring
    have h2 : HasDerivAt (fun s => c * (1 - 2 * s)) (-2 * c) t := by
      have hi : HasDerivAt (fun s => 1 - 2 * s) (-2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
      convert hi.const_mul c using 1
      ring
    convert (h1.sub_const Δ).sub h2 using 1
    ring
  have hφ''_strictMono : StrictMonoOn φ'' (Set.Icc 0 1) := by
    intro x hx y hy hxy
    simp only [φ'']
    have hdx : 0 < 1 + x * a := hden_pos x hx
    have hdy : 0 < 1 + y * a := hden_pos y hy
    have hlt : 1 + x * a < 1 + y * a := by nlinarith
    have hsq : (1 + x * a) ^ 2 < (1 + y * a) ^ 2 := by nlinarith
    have hinv : a ^ 2 / (1 + y * a) ^ 2 < a ^ 2 / (1 + x * a) ^ 2 :=
      div_lt_div_of_pos_left (pow_pos ha_pos 2) (pow_pos hdx 2) hsq
    rw [neg_div, neg_div]; linarith
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by
    simp only [φ, one_mul, sub_self, mul_zero, sub_zero, ha_def]
    ring_nf
    simp [Real.log_exp]
  have hφ'1 : φ' 1 = 0 := by
    simp only [φ', one_mul, ha_def]
    rw [show 1 + (Real.exp Δ - 1) = Real.exp Δ by ring]
    rw [hc_eq]
    have he : Real.exp (-Δ) = (Real.exp Δ)⁻¹ := Real.exp_neg Δ
    rw [he]
    field_simp [(Real.exp_pos Δ).ne']
    ring
  have hnonneg : 0 ≤ φ q := by
    by_contra hneg
    push Not at hneg
    have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hq1⟩
    have hcont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨tmin, htmin_mem, htmin_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont
    have htmin_neg : φ tmin < 0 := lt_of_le_of_lt (htmin_min hq_mem) hneg
    have htmin_pos : 0 < tmin := by
      rcases eq_or_lt_of_le htmin_mem.1 with h | h
      · exfalso; rw [← h, hφ0] at htmin_neg; linarith
      · exact h
    have htmin_lt1 : tmin < 1 := by
      rcases eq_or_lt_of_le htmin_mem.2 with h | h
      · exfalso; rw [h, hφ1] at htmin_neg; linarith
      · exact h
    have hφ'_tmin : φ' tmin = 0 :=
      (htmin_min.isLocalMin (Icc_mem_nhds htmin_pos htmin_lt1)).hasDerivAt_eq_zero
        (hφ_deriv tmin htmin_mem)
    have hcont0 : ContinuousOn φ (Set.Icc 0 tmin) :=
      hcont.mono (Set.Icc_subset_Icc_right htmin_mem.2)
    have hdiff0 : ∀ x ∈ Set.Ioo 0 tmin, HasDerivAt φ (φ' x) x :=
      fun x hx => hφ_deriv x ⟨hx.1.le, le_trans hx.2.le htmin_mem.2⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope φ φ' htmin_pos hcont0 hdiff0
    have hφ'_u_neg : φ' u < 0 := by
      rw [hu_eq, hφ0, sub_zero, sub_zero]
      exact div_neg_of_neg_of_pos htmin_neg htmin_pos
    have hcont1 : ContinuousOn φ (Set.Icc tmin 1) :=
      hcont.mono (Set.Icc_subset_Icc_left htmin_mem.1)
    have hdiff1 : ∀ x ∈ Set.Ioo tmin 1, HasDerivAt φ (φ' x) x :=
      fun x hx => hφ_deriv x ⟨le_trans htmin_mem.1 hx.1.le, hx.2.le⟩
    obtain ⟨v, hv_mem, hv_eq⟩ := exists_hasDerivAt_eq_slope φ φ' htmin_lt1 hcont1 hdiff1
    have hφ'_v_pos : 0 < φ' v := by
      rw [hv_eq, hφ1, zero_sub]
      exact div_pos (neg_pos.mpr htmin_neg) (sub_pos.mpr htmin_lt1)
    have hφ'_cont : ContinuousOn φ' (Set.Icc 0 1) :=
      fun t ht => (hφ'_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨w1, hw1_mem, hw1_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hu_mem.2
      (hφ'_cont.mono (Set.Icc_subset_Icc hu_mem.1.le htmin_mem.2))
      (fun x hx => hφ'_deriv x ⟨le_trans hu_mem.1.le hx.1.le, le_trans hx.2.le htmin_mem.2⟩)
    have hφ''_w1_pos : 0 < φ'' w1 := by
      rw [hw1_eq, hφ'_tmin, zero_sub]
      exact div_pos (neg_pos.mpr hφ'_u_neg) (sub_pos.mpr hu_mem.2)
    obtain ⟨w2, hw2_mem, hw2_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hv_mem.2
      (hφ'_cont.mono (Set.Icc_subset_Icc (le_trans htmin_mem.1 hv_mem.1.le) le_rfl))
      (fun x hx => hφ'_deriv x ⟨le_trans htmin_mem.1 (le_trans hv_mem.1.le hx.1.le), hx.2.le⟩)
    have hφ''_w2_neg : φ'' w2 < 0 := by
      rw [hw2_eq, hφ'1, zero_sub]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hφ'_v_pos) (sub_pos.mpr hv_mem.2)
    have hw1_in : w1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hu_mem.1.le hw1_mem.1.le, le_trans hw1_mem.2.le htmin_mem.2⟩
    have hw2_in : w2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans htmin_mem.1 (le_trans hv_mem.1.le hw2_mem.1.le), hw2_mem.2.le⟩
    have hw1_lt_w2 : w1 < w2 := lt_trans hw1_mem.2 (lt_trans hv_mem.1 hw2_mem.1)
    have := hφ''_strictMono hw1_in hw2_in hw1_lt_w2
    linarith
  simp only [φ, ha_def] at hnonneg
  have : 1 + q * (Real.exp Δ - 1) = 1 - q + q * Real.exp Δ := by ring
  rw [this] at hnonneg
  linarith [hc_def]

theorem two_point_c2pt_interval {L a b q : ℝ} (hL : 0 < L)
    (hab : a ≤ b) (hspan : b - a ≤ L) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    c2pt L * q * (1 - q) * (b - a) ^ 2 ≤
      Real.log ((1 - q) * Real.exp a + q * Real.exp b) - ((1 - q) * a + q * b) := by
  set Δ := b - a with hΔ_def
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [hΔ_def]
    rw [show (1 - q) * Real.exp a + q * Real.exp a = Real.exp a by ring, Real.log_exp]
    linarith
  · have hΔ_pos : 0 < Δ := by linarith
    have hmono : c2pt L ≤ c2pt Δ :=
      c2pt_antitoneOn hΔ_pos hL hspan
    have htwo := two_point_c2pt hΔ_pos hq0 hq1
    have hshift :
        Real.log ((1 - q) * Real.exp a + q * Real.exp b) - ((1 - q) * a + q * b) =
        Real.log (1 - q + q * Real.exp Δ) - q * Δ := by
      have hfac : (1 - q) * Real.exp a + q * Real.exp b =
          Real.exp a * (1 - q + q * Real.exp Δ) := by
        have hb : Real.exp b = Real.exp a * Real.exp Δ := by
          rw [← Real.exp_add]; congr 1; linarith
        rw [hb]; ring
      have hp : 0 < 1 - q + q * Real.exp Δ := by
        have := Real.exp_pos Δ
        by_cases hqz : q = 0
        · simp [hqz]
        · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
          nlinarith
      rw [hfac, Real.log_mul (Real.exp_pos a).ne' hp.ne', Real.log_exp]
      linarith
    rw [hshift]
    calc c2pt L * q * (1 - q) * Δ ^ 2
        ≤ c2pt Δ * q * (1 - q) * Δ ^ 2 := by
          have : 0 ≤ q * (1 - q) * Δ ^ 2 := by positivity
          nlinarith
      _ ≤ Real.log (1 - q + q * Real.exp Δ) - q * Δ := htwo

theorem log_sum_exp_sub_mean_ge_c2pt_var
    {n : ℕ} (p z : Fin n → ℝ) (L : ℝ) (hL : 0 < L)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ L) :
    c2pt L * ∑ i, p i * (z i - ∑ j, p j * z j) ^ 2 ≤
      Real.log (∑ i, p i * Real.exp (z i)) - ∑ i, p i * z i := by
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0; simp at hpsum
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  set c : ℝ := c2pt L with hc_def
  let E : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun q w => ∑ i, q i * Real.exp (w i)
  let m : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun q w => ∑ i, q i * w i
  let V : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun q w => ∑ i, q i * (w i - m q w) ^ 2
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun qw => Real.log (E qw.1 qw.2) - m qw.1 qw.2 - c * V qw.1 qw.2
  let simpSet : Set (Fin n → ℝ) := {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
  let dom : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    simpSet ×ˢ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) L)
  have hE_pos : ∀ q ∈ simpSet, ∀ w : Fin n → ℝ, 0 < E q w := by
    intro q hq w
    have hne : ∃ i, 0 < q i := by
      by_contra hall; push Not at hall
      have hle : ∑ i, q i ≤ 0 := Finset.sum_nonpos (fun i _ => hall i)
      linarith [hq.2]
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hq.1 i) (Real.exp_pos _).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.exp_pos _)⟩
  have hsimp_compact : IsCompact simpSet := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
    · have hsimp_eq : simpSet = (⋂ i : Fin n, {q : Fin n → ℝ | 0 ≤ q i}) ∩
          {q : Fin n → ℝ | ∑ i : Fin n, q i = 1} := by
        ext q; simp [simpSet]
      rw [hsimp_eq]
      exact (isClosed_iInter fun i : Fin n => isClosed_le continuous_const (continuous_apply (A := fun _ : Fin n => ℝ) i)).inter
        (isClosed_eq (by fun_prop : Continuous fun q : Fin n → ℝ => ∑ i : Fin n, q i) continuous_const)
    · intro q hq i _
      refine ⟨hq.1 i, ?_⟩
      calc q i ≤ ∑ j : Fin n, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
        _ = 1 := hq.2
  have hdom_compact : IsCompact dom :=
    hsimp_compact.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hF_cont : ContinuousOn F dom := by
    have hEc : Continuous (fun qw : (Fin n → ℝ) × (Fin n → ℝ) => E qw.1 qw.2) := by
      dsimp [E]; fun_prop
    have hmc : Continuous (fun qw : (Fin n → ℝ) × (Fin n → ℝ) => m qw.1 qw.2) := by
      dsimp [m]; fun_prop
    have hVc : Continuous (fun qw : (Fin n → ℝ) × (Fin n → ℝ) => V qw.1 qw.2) := by
      dsimp [V]; fun_prop
    intro qw hqw
    have h1 : ContinuousAt (fun x : (Fin n → ℝ) × (Fin n → ℝ) => Real.log (E x.1 x.2)) qw :=
      (Real.continuousAt_log (hE_pos qw.1 hqw.1 qw.2).ne').comp
        (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) => E x.1 x.2) hEc.continuousAt
    exact ((h1.sub hmc.continuousAt).sub (hVc.continuousAt.const_mul c)).continuousWithinAt
  have hpz_mem : (p, z) ∈ dom := ⟨⟨hp, hpsum⟩, fun i _ => hz i⟩
  obtain ⟨⟨pstar, zstar⟩, hpzstar_mem, hpzstar_min⟩ :=
    hdom_compact.exists_isMinOn ⟨(p, z), hpz_mem⟩ hF_cont
  suffices hge0 : 0 ≤ F (pstar, zstar) by
    have hle : F (pstar, zstar) ≤ F (p, z) := hpzstar_min hpz_mem
    have : 0 ≤ F (p, z) := le_trans hge0 hle
    dsimp [F, E, m, V] at this; linarith
  have hpstar_mem : pstar ∈ simpSet := hpzstar_mem.1
  have hzstar_mem : ∀ i, 0 ≤ zstar i ∧ zstar i ≤ L := fun i => hpzstar_mem.2 i (Set.mem_univ i)
  set E0 : ℝ := E pstar zstar with hE0_def
  set m0 : ℝ := m pstar zstar with hm0_def
  set V0 : ℝ := V pstar zstar with hV0_def
  have hE0_pos : 0 < E0 := hE_pos pstar hpstar_mem zstar
  let h : ℝ → ℝ := fun x => Real.exp x / E0 - x - c * (x - m0) ^ 2
  let h' : ℝ → ℝ := fun x => Real.exp x / E0 - 1 - 2 * c * (x - m0)
  let h'' : ℝ → ℝ := fun x => Real.exp x / E0 - 2 * c
  have hh_deriv : ∀ x, HasDerivAt h (h' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.exp t / E0) (Real.exp x / E0) x :=
      (Real.hasDerivAt_exp x).div_const E0
    have h2 : HasDerivAt (fun t => c * (t - m0) ^ 2) (2 * c * (x - m0)) x := by
      have hp : HasDerivAt (fun t => (t - m0) ^ 2) (2 * (x - m0)) x := by
        have hsub : HasDerivAt (fun t : ℝ => t - m0) 1 x := (hasDerivAt_id x).sub_const m0
        convert hsub.pow 2 using 1; ring
      convert hp.const_mul c using 1; ring
    exact ((h1.sub (hasDerivAt_id x)).sub h2).congr_deriv (by dsimp [h'])
  have hh'_deriv : ∀ x, HasDerivAt h' (h'' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.exp t / E0) (Real.exp x / E0) x :=
      (Real.hasDerivAt_exp x).div_const E0
    have h2 : HasDerivAt (fun t => 2 * c * (t - m0)) (2 * c) x := by
      simpa using ((hasDerivAt_id x).sub_const m0).const_mul (2 * c)
    exact (h1.sub_const 1).sub h2
  set lam : ℝ := 1 - m0 - c * V0 with hlam_def
  have hvar_id : ∀ (q w : Fin n → ℝ), ∑ j, q j = 1 →
      V q w = (∑ j, q j * w j ^ 2) - (m q w) ^ 2 := by
    intro q w hqs
    dsimp [V]
    have : ∀ j, q j * (w j - m q w) ^ 2 =
        q j * w j ^ 2 - 2 * m q w * (q j * w j) + (m q w) ^ 2 * q j := by
      intro j; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hqs]
    dsimp [m]; ring
  have hV0_eq : V0 = (∑ j, pstar j * zstar j ^ 2) - m0 ^ 2 :=
    hvar_id pstar zstar hpstar_mem.2
  have hfoc : ∀ i : Fin n, lam ≤ h (zstar i) := by
    intro i
    let path : ℝ → (Fin n → ℝ) := fun t j => (1 - t) * pstar j + t * (if j = i then 1 else 0)
    have hpath_sum : ∀ t, ∑ j, path t j = 1 := by
      intro t; dsimp [path]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpstar_mem.2, mul_one, ← Finset.mul_sum]
      simp
    have hpath_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (path t, zstar) ∈ dom := by
      intro t ht
      refine ⟨⟨fun j => ?_, hpath_sum t⟩, hpzstar_mem.2⟩
      dsimp [path]; split_ifs <;> nlinarith [hpstar_mem.1 j, ht.1, ht.2]
    have hpath_E : ∀ t, E (path t) zstar = (1 - t) * E0 + t * Real.exp (zstar i) := by
      intro t; dsimp [E, path, E0]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; simp
    have hpath_m : ∀ t, m (path t) zstar = (1 - t) * m0 + t * zstar i := by
      intro t; dsimp [m, path, m0]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; simp
    have hpath_S2 : ∀ t, ∑ j, path t j * zstar j ^ 2 =
        (1 - t) * (∑ j, pstar j * zstar j ^ 2) + t * zstar i ^ 2 := by
      intro t; dsimp [path]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; simp
    have hd_path : HasDerivAt (fun t => F (path t, zstar)) (h (zstar i) - lam) 0 := by
      have hdE : HasDerivAt (fun t => E (path t) zstar) (Real.exp (zstar i) - E0) 0 := by
        simp_rw [hpath_E]
        have h1 : HasDerivAt (fun t => (1 - t) * E0) (-E0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const E0
        have h2 : HasDerivAt (fun t => t * Real.exp (zstar i)) (Real.exp (zstar i)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (zstar i))
        convert h1.add h2 using 1; ring
      have hdlog : HasDerivAt (fun t => Real.log (E (path t) zstar))
          (Real.exp (zstar i) / E0 - 1) 0 := by
        have hE0' : E (path 0) zstar = E0 := by rw [hpath_E]; ring
        have := hdE.log (by rw [hE0']; exact hE0_pos.ne')
        rw [hE0'] at this
        convert this using 1; field_simp [hE0_pos.ne']
      have hdm : HasDerivAt (fun t => m (path t) zstar) (zstar i - m0) 0 := by
        simp_rw [hpath_m]
        have h1 : HasDerivAt (fun t => (1 - t) * m0) (-m0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const m0
        have h2 : HasDerivAt (fun t => t * zstar i) (zstar i) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (zstar i)
        convert h1.add h2 using 1; ring
      have hdS2 : HasDerivAt (fun t => ∑ j, path t j * zstar j ^ 2)
          (zstar i ^ 2 - ∑ j, pstar j * zstar j ^ 2) 0 := by
        simp_rw [hpath_S2]
        have h1 : HasDerivAt (fun t => (1 - t) * (∑ j, pstar j * zstar j ^ 2))
            (-(∑ j, pstar j * zstar j ^ 2)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const _
        have h2 : HasDerivAt (fun t => t * zstar i ^ 2) (zstar i ^ 2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (zstar i ^ 2)
        convert h1.add h2 using 1; ring
      have hdm2 : HasDerivAt (fun t => (m (path t) zstar) ^ 2) (2 * m0 * (zstar i - m0)) 0 := by
        have hm0' : m (path 0) zstar = m0 := by rw [hpath_m]; ring
        convert hdm.pow 2 using 1; rw [hm0']; ring
      have hdV : HasDerivAt (fun t => V (path t) zstar) ((zstar i - m0) ^ 2 - V0) 0 := by
        have heq : (fun t => V (path t) zstar) =
            (fun t => (∑ j, path t j * zstar j ^ 2) - (m (path t) zstar) ^ 2) := by
          ext t; exact hvar_id (path t) zstar (hpath_sum t)
        rw [heq]
        convert hdS2.sub hdm2 using 1; rw [hV0_eq]; ring
      convert (hdlog.sub hdm).sub (hdV.const_mul c) using 1
      dsimp [h, lam]; ring
    have hnonneg_d : 0 ≤ h (zstar i) - lam := by
      by_contra hlt; push Not at hlt
      have htend : Filter.Tendsto (fun t : ℝ => (F (path t, zstar) - F (path 0, zstar)) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (h (zstar i) - lam)) := by
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_path).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := ({0}ᶜ : Set ℝ))
            (fun t ht => ne_of_gt ht))
        refine hslope.congr (fun t => ?_)
        simp [slope_def_field]
      obtain ⟨t, ht_neg, ht_oo⟩ :=
        ((htend.eventually (Iio_mem_nhds hlt)).and
          (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
      have h0_eq : path 0 = pstar := by ext j; simp [path]
      have hge : F (pstar, zstar) ≤ F (path t, zstar) :=
        hpzstar_min (hpath_mem t ⟨ht_oo.1.le, ht_oo.2.le⟩)
      rw [h0_eq] at ht_neg
      linarith [div_nonneg (sub_nonneg.mpr hge) ht_oo.1.le]
    linarith
  have hsum_zero : ∑ i, pstar i * (h (zstar i) - lam) = 0 := by
    have : ∑ i, pstar i * h (zstar i) = lam := by
      dsimp [h, lam]
      have hdiv_sum : ∑ i, pstar i * (Real.exp (zstar i) / E0) = (∑ i, pstar i * Real.exp (zstar i)) / E0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hterm1 : ∑ i, pstar i * (Real.exp (zstar i) / E0 - zstar i - c * (zstar i - m0) ^ 2) =
          (∑ i, pstar i * (Real.exp (zstar i) / E0)) - (∑ i, pstar i * zstar i) -
            c * (∑ i, pstar i * (zstar i - m0) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hterm1, hdiv_sum]
      change E0 / E0 - m0 - c * V0 = 1 - m0 - c * V0
      rw [div_self hE0_pos.ne']
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpstar_mem.2, one_mul, this, sub_self]
  have heq_on_supp : ∀ i : Fin n, 0 < pstar i → h (zstar i) = lam := by
    intro i hi
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hpstar_mem.1 j) (sub_nonneg.mpr (hfoc j)))).mp
      hsum_zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with hpi | hhi <;> linarith
  have hfoc_z : ∀ i : Fin n, 0 < pstar i → 0 < zstar i → zstar i < L → h' (zstar i) = 0 := by
    intro i hpi hz0 hzL
    let w : ℝ → (Fin n → ℝ) := fun x => Function.update zstar i x
    have hw_mem : ∀ x ∈ Set.Icc (0 : ℝ) L, (pstar, w x) ∈ dom := by
      intro x hx
      refine ⟨hpstar_mem, fun j _ => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa [w] using hx
      · simp [w, hj, hzstar_mem j]
    have hd_w : HasDerivAt (fun x => F (pstar, w x)) (pstar i * h' (zstar i)) (zstar i) := by
      have hw_E : ∀ x, E pstar (w x) = E0 + pstar i * (Real.exp x - Real.exp (zstar i)) := by
        intro x; dsimp [E, E0, w]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => pstar j * Real.exp (zstar j)) (Finset.mem_univ i)]
        have : ∑ j ∈ Finset.univ.erase i, pstar j * Real.exp (Function.update zstar i x j) =
               ∑ j ∈ Finset.univ.erase i, pstar j * Real.exp (zstar j) :=
          Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
        rw [this, Function.update_self]; ring
      have hw_m : ∀ x, m pstar (w x) = m0 + pstar i * (x - zstar i) := by
        intro x; dsimp [m, m0, w]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => pstar j * zstar j) (Finset.mem_univ i)]
        have : ∑ j ∈ Finset.univ.erase i, pstar j * Function.update zstar i x j =
               ∑ j ∈ Finset.univ.erase i, pstar j * zstar j :=
          Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
        rw [this, Function.update_self]; ring
      have hw_S2 : ∀ x, ∑ j, pstar j * (w x j) ^ 2 =
          (∑ j, pstar j * zstar j ^ 2) + pstar i * (x ^ 2 - zstar i ^ 2) := by
        intro x; dsimp [w]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => pstar j * zstar j ^ 2) (Finset.mem_univ i)]
        have : ∑ j ∈ Finset.univ.erase i, pstar j * (Function.update zstar i x j) ^ 2 =
               ∑ j ∈ Finset.univ.erase i, pstar j * zstar j ^ 2 :=
          Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
        rw [this, Function.update_self]; ring
      have hdE : HasDerivAt (fun x => E pstar (w x)) (pstar i * Real.exp (zstar i)) (zstar i) := by
        simp_rw [hw_E]
        convert (((Real.hasDerivAt_exp (zstar i)).sub_const (Real.exp (zstar i))).const_mul (pstar i)).const_add E0 using 1
      have hdlog : HasDerivAt (fun x => Real.log (E pstar (w x)))
          (pstar i * Real.exp (zstar i) / E0) (zstar i) := by
        have hE0' : E pstar (w (zstar i)) = E0 := by rw [hw_E]; ring
        have := hdE.log (by rw [hE0']; exact hE0_pos.ne')
        rw [hE0'] at this; exact this
      have hdm : HasDerivAt (fun x => m pstar (w x)) (pstar i) (zstar i) := by
        simp_rw [hw_m]
        have h1 : HasDerivAt (fun x : ℝ => m0 + pstar i * (x - zstar i)) (pstar i * 1) (zstar i) :=
          (((hasDerivAt_id (zstar i)).sub_const (zstar i)).const_mul (pstar i)).const_add m0
        exact h1.congr_deriv (by ring)
      have hdS2 : HasDerivAt (fun x => ∑ j, pstar j * (w x j) ^ 2)
          (pstar i * (2 * zstar i)) (zstar i) := by
        simp_rw [hw_S2]
        convert (((hasDerivAt_pow 2 (zstar i)).sub_const (zstar i ^ 2)).const_mul (pstar i)).const_add _ using 1
        ring
      have hdm2 : HasDerivAt (fun x => (m pstar (w x)) ^ 2) (2 * m0 * pstar i) (zstar i) := by
        have hm0' : m pstar (w (zstar i)) = m0 := by rw [hw_m]; ring
        convert hdm.pow 2 using 1; rw [hm0']; ring
      have hdV : HasDerivAt (fun x => V pstar (w x))
          (2 * pstar i * (zstar i - m0)) (zstar i) := by
        have heq : (fun x => V pstar (w x)) =
            (fun x => (∑ j, pstar j * (w x j) ^ 2) - (m pstar (w x)) ^ 2) := by
          ext x; exact hvar_id pstar (w x) hpstar_mem.2
        rw [heq]
        convert hdS2.sub hdm2 using 1; ring
      convert (hdlog.sub hdm).sub (hdV.const_mul c) using 1
      dsimp [h']; ring
    have hloc : IsLocalMin (fun x => F (pstar, w x)) (zstar i) := by
      filter_upwards [Icc_mem_nhds hz0 hzL] with x hx
      have hw0 : w (zstar i) = zstar := by simp [w]
      rw [hw0]; exact hpzstar_min (hw_mem x hx)
    have hzero : pstar i * h' (zstar i) = 0 := hloc.hasDerivAt_eq_zero hd_w
    exact (mul_eq_zero.mp hzero).resolve_left hpi.ne'
  set supp : Finset (Fin n) := Finset.univ.filter (fun i => 0 < pstar i)
  set vals : Finset ℝ := Finset.image zstar supp
  have hcard_le2 : vals.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    have hsort : ∃ a b d : ℝ, a ∈ vals ∧ b ∈ vals ∧ d ∈ vals ∧ a < b ∧ b < d := by
      rcases lt_or_gt_of_ne h12 with h12' | h12'
      · rcases lt_or_gt_of_ne h23 with h23' | h23'
        · exact ⟨x1, x2, x3, hx1, hx2, hx3, h12', h23'⟩
        · rcases lt_or_gt_of_ne h13 with h13' | h13'
          · exact ⟨x1, x3, x2, hx1, hx3, hx2, h13', h23'⟩
          · exact ⟨x3, x1, x2, hx3, hx1, hx2, h13', h12'⟩
      · rcases lt_or_gt_of_ne h13 with h13' | h13'
        · exact ⟨x2, x1, x3, hx2, hx1, hx3, h12', h13'⟩
        · rcases lt_or_gt_of_ne h23 with h23' | h23'
          · exact ⟨x2, x3, x1, hx2, hx3, hx1, h23', h13'⟩
          · exact ⟨x3, x2, x1, hx3, hx2, hx1, h23', h12'⟩
    obtain ⟨a, b, d, ha, hb, hd, hab, hbd⟩ := hsort
    rcases Finset.mem_image.mp ha with ⟨ia, hia, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨ib, hib, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨id_, hid, rfl⟩
    have hha : h (zstar ia) = lam := heq_on_supp ia (Finset.mem_filter.mp hia).2
    have hhb : h (zstar ib) = lam := heq_on_supp ib (Finset.mem_filter.mp hib).2
    have hhd : h (zstar id_) = lam := heq_on_supp id_ (Finset.mem_filter.mp hid).2
    have hh'_b : h' (zstar ib) = 0 :=
      hfoc_z ib (Finset.mem_filter.mp hib).2
        (lt_of_le_of_lt (hzstar_mem ia).1 hab) (lt_of_lt_of_le hbd (hzstar_mem id_).2)
    obtain ⟨u, hu_mem, hh'_u⟩ := exists_hasDerivAt_eq_zero hab
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (by rw [hha, hhb]) (fun x _ => hh_deriv x)
    obtain ⟨v, hv_mem, hh'_v⟩ := exists_hasDerivAt_eq_zero hbd
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (by rw [hhb, hhd]) (fun x _ => hh_deriv x)
    obtain ⟨w1, hw1_mem, hh''_w1⟩ := exists_hasDerivAt_eq_zero hu_mem.2
      (fun x _ => (hh'_deriv x).continuousAt.continuousWithinAt)
      (by rw [hh'_u, hh'_b]) (fun x _ => hh'_deriv x)
    obtain ⟨w2, hw2_mem, hh''_w2⟩ := exists_hasDerivAt_eq_zero hv_mem.1
      (fun x _ => (hh'_deriv x).continuousAt.continuousWithinAt)
      (by rw [hh'_b, hh'_v]) (fun x _ => hh'_deriv x)
    have hlt_exp : Real.exp w1 < Real.exp w2 :=
      Real.exp_lt_exp.mpr (lt_trans hw1_mem.2 hw2_mem.1)
    have hdiv : Real.exp w1 / E0 < Real.exp w2 / E0 :=
      div_lt_div_of_pos_right hlt_exp hE0_pos
    dsimp [h''] at hh''_w1 hh''_w2
    linarith
  have hp_zero_off : ∀ i : Fin n, i ∉ supp → pstar i = 0 := by
    intro i hi
    have hle : pstar i ≤ 0 := by
      by_contra h; push Not at h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    linarith [hpstar_mem.1 i]
  have hsum_on_supp : ∀ g : ℝ → ℝ, ∑ i, pstar i * g (zstar i) = ∑ i ∈ supp, pstar i * g (zstar i) := by
    intro g
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hp_zero_off i hi, zero_mul])
  have hvals_ne : vals.Nonempty := by
    have : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ i, pstar i = 0 :=
        Finset.sum_eq_zero (fun i _ => hp_zero_off i (by simp [hempty]))
      linarith [hpstar_mem.2]
    exact this.image zstar
  have hcases : vals.card = 1 ∨ vals.card = 2 := by
    have hpos : 0 < vals.card := hvals_ne.card_pos
    omega
  rcases hcases with hc1 | hc2
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
    have hall_a : ∀ i ∈ supp, zstar i = a := by
      intro i hi
      have : zstar i ∈ vals := Finset.mem_image_of_mem zstar hi
      rw [ha_eq, Finset.mem_singleton] at this; exact this
    have hE_eq : E0 = Real.exp a := by
      change ∑ i, pstar i * Real.exp (zstar i) = Real.exp a
      rw [hsum_on_supp]
      rw [Finset.sum_congr rfl (fun i hi => by rw [hall_a i hi]), ← Finset.sum_mul]
      have hs : ∑ i ∈ supp, pstar i = 1 := by
        simpa [hp_zero_off] using (show ∑ i ∈ supp, pstar i = ∑ i, pstar i from
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp_zero_off i hi))
          |>.trans hpstar_mem.2
      rw [hs, one_mul]
    have hm_eq : m0 = a := by
      change ∑ i, pstar i * zstar i = a
      have hsub := hsum_on_supp id
      simp only [id_eq] at hsub
      rw [hsub, Finset.sum_congr rfl (g := fun i => pstar i * a)
        (fun i hi => by simp [hall_a i hi]), ← Finset.sum_mul]
      have hs : ∑ i ∈ supp, pstar i = 1 :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp_zero_off i hi)).trans hpstar_mem.2
      rw [hs, one_mul]
    have hV_eq : V0 = 0 := by
      change ∑ i, pstar i * (zstar i - m0) ^ 2 = 0
      rw [hsum_on_supp (fun x => (x - m0) ^ 2),
          Finset.sum_eq_zero (fun i hi => by rw [hall_a i hi, hm_eq]; ring)]
    change 0 ≤ Real.log E0 - m0 - c * V0
    rw [hE_eq, hm_eq, hV_eq, Real.log_exp]; ring_nf; rfl
  · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hc2
    set a := min x y
    set b := max x y
    have hab : a ≤ b := min_le_max
    have hvals_ab : vals = {a, b} := by
      rw [hxy_eq]; rcases le_total x y with h | h
      · simp [a, b, min_eq_left h, max_eq_right h]
      · simp [a, b, min_eq_right h, max_eq_left h, Finset.pair_comm]
    have hab_lt : a < b := by
      rcases lt_or_gt_of_ne hxy with h | h <;> simp [a, b, h.le, h]
    have ha_mem : a ∈ vals := by rw [hvals_ab]; simp
    have hb_mem : b ∈ vals := by rw [hvals_ab]; simp
    have ha_icc : a ∈ Set.Icc (0 : ℝ) L := by
      rcases Finset.mem_image.mp ha_mem with ⟨i, _, hi⟩; rw [← hi]; exact hzstar_mem i
    have hb_icc : b ∈ Set.Icc (0 : ℝ) L := by
      rcases Finset.mem_image.mp hb_mem with ⟨i, _, hi⟩; rw [← hi]; exact hzstar_mem i
    set sb : Finset (Fin n) := supp.filter (fun i => zstar i = b)
    set q : ℝ := ∑ i ∈ sb, pstar i
    have hq0 : 0 ≤ q := Finset.sum_nonneg (fun i _ => hpstar_mem.1 i)
    have hsum_supp : ∑ i ∈ supp, pstar i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp_zero_off i hi)).trans hpstar_mem.2
    have hq1 : q ≤ 1 := by
      calc q ≤ ∑ i ∈ supp, pstar i := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun i _ _ => hpstar_mem.1 i)
        _ = 1 := hsum_supp
    have hsplit : ∀ g : ℝ → ℝ, ∑ i, pstar i * g (zstar i) = (1 - q) * g a + q * g b := by
      intro g
      rw [hsum_on_supp, ← Finset.sum_filter_add_sum_filter_not supp (fun i => zstar i = b)]
      have hb_part : ∑ i ∈ supp.filter (fun i => zstar i = b), pstar i * g (zstar i) = q * g b := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
        rw [← Finset.sum_mul]
      have ha_part : ∑ i ∈ supp.filter (fun i => ¬zstar i = b), pstar i * g (zstar i) = (1 - q) * g a := by
        have hza : ∀ i ∈ supp.filter (fun i => ¬zstar i = b), zstar i = a := by
          intro i hi
          have hm : zstar i ∈ vals := Finset.mem_image_of_mem zstar (Finset.mem_filter.mp hi).1
          rw [hvals_ab, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_right (Finset.mem_filter.mp hi).2
        rw [Finset.sum_congr rfl (fun i hi => by rw [hza i hi]), ← Finset.sum_mul]
        congr 1
        have htot := Finset.sum_filter_add_sum_filter_not supp (fun i => zstar i = b) pstar
        rw [hsum_supp] at htot; linarith
      rw [hb_part, ha_part, add_comm]
    have hE_eq : E0 = (1 - q) * Real.exp a + q * Real.exp b := hsplit Real.exp
    have hm_eq : m0 = (1 - q) * a + q * b := by simpa using hsplit id
    have hV_eq : V0 = q * (1 - q) * (b - a) ^ 2 := by
      change ∑ i, pstar i * (zstar i - m0) ^ 2 = q * (1 - q) * (b - a) ^ 2
      rw [hsplit (fun t => (t - m0) ^ 2), hm_eq]; ring
    have hspan : b - a ≤ L := by linarith [ha_icc.1, hb_icc.2]
    have h2 := two_point_c2pt_interval hL hab hspan hq0 hq1
    change 0 ≤ Real.log E0 - m0 - c * V0
    rw [hE_eq, hm_eq, hV_eq, hc_def]
    linarith

end ReverseBrunnMinkowskiLB
