module

public import ReverseBrunnMinkowskiLB.GaussianMehler
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


open scoped BigOperators
open Real MeasureTheory Set Finset

public section

namespace ReverseBrunnMinkowskiLB

private lemma iAdd {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

private lemma iSub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x - g x) := hf.sub hg

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
      integrable_sum_finset s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

@[expose] noncomputable def bHalfSq : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * bHalfSq k

lemma bHalfSq_pos (k : ℕ) : 0 < bHalfSq k := by
  induction k with
  | zero => simp [bHalfSq]
  | succ k ih =>
    unfold bHalfSq; exact mul_pos (by positivity) ih

lemma bHalfSq_le_one (k : ℕ) : bHalfSq k ≤ 1 := by
  induction k with
  | zero => simp [bHalfSq]
  | succ k ih =>
    unfold bHalfSq
    have hfrac : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [bHalfSq_pos k]

lemma summable_bHalfSq_mul_pow {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ => bHalfSq k * z ^ k) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) (fun k => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (bHalfSq_pos k)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) k) (bHalfSq_le_one k)

theorem hasSum_bHalfSq {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ => bHalfSq k * z ^ k) (Real.sqrt (1 - z))⁻¹ := by
  let s : ℝ → ℝ := fun w => ∑' k : ℕ, bHalfSq k * w ^ k
  have hs_deriv : ∀ w : ℝ, |w| < 1 →
      HasDerivAt s (∑' k : ℕ, bHalfSq k * ((k : ℝ) * w ^ (k - 1))) w := by
    intro w hw
    obtain ⟨r, hwr, hr1⟩ := exists_between hw
    have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg w) hwr
    have hsum_maj : Summable (fun k : ℕ => (k : ℝ) * r ^ (k - 1)) := by
      have h1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
        have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr_pos])
        have hg := summable_geometric_of_lt_one hr_pos.le hr1
        have hadd := this.add hg
        refine hadd.congr (fun k => by push_cast; ring)
      exact (summable_nat_add_iff 1).mp (by simpa using h1)
    have hbound : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
        ‖bHalfSq k * ((k : ℝ) * y ^ (k - 1))‖ ≤ (k : ℝ) * r ^ (k - 1) := by
      intro k y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have h1 : ‖bHalfSq k * ((k : ℝ) * y ^ (k - 1))‖ ≤ (k : ℝ) * |y| ^ (k - 1) := by
        rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (bHalfSq_pos k), abs_of_nonneg (Nat.cast_nonneg k)]
        exact mul_le_of_le_one_left (by positivity) (bHalfSq_le_one k)
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy.le (k - 1)) (Nat.cast_nonneg k))
    have hterm_deriv : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
        HasDerivAt (fun x : ℝ => bHalfSq k * x ^ k) (bHalfSq k * ((k : ℝ) * y ^ (k - 1))) y := by
      intro k y _; exact (hasDerivAt_pow k y).const_mul (bHalfSq k)
    have hmem : w ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hwr
    have hsum0 : Summable (fun k : ℕ => bHalfSq k * (0 : ℝ) ^ k) :=
      summable_bHalfSq_mul_pow (by norm_num)
    exact hasDerivAt_tsum_of_isPreconnected hsum_maj
      Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected hterm_deriv hbound
      (Metric.mem_ball_self hr_pos) hsum0 hmem
  have hode : ∀ w : ℝ, |w| < 1 →
      2 * (1 - w) * (∑' k : ℕ, bHalfSq k * ((k : ℝ) * w ^ (k - 1))) = s w := by
    intro w hw
    have hsum_d : Summable (fun k : ℕ => bHalfSq k * ((k : ℝ) * w ^ (k - 1))) := by
      obtain ⟨r, hwr, hr1⟩ := exists_between hw
      have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg w) hwr
      have h1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
        have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr_pos])
        exact (this.add (summable_geometric_of_lt_one hr_pos.le hr1)).congr (fun k => by push_cast; ring)
      have hmaj : Summable (fun k : ℕ => (k : ℝ) * r ^ (k - 1)) := (summable_nat_add_iff 1).mp (by simpa using h1)
      refine Summable.of_norm_bounded hmaj (fun k => ?_)
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (bHalfSq_pos k), abs_of_nonneg (Nat.cast_nonneg k)]
      exact le_trans (mul_le_of_le_one_left (by positivity) (bHalfSq_le_one k))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hwr.le (k - 1)) (Nat.cast_nonneg k))
    have hshift : ∑' k : ℕ, bHalfSq k * ((k : ℝ) * w ^ (k - 1)) =
        ∑' k : ℕ, bHalfSq (k + 1) * (((k + 1 : ℕ) : ℝ) * w ^ k) := by
      rw [hsum_d.tsum_eq_zero_add]; simp
    have hrec : ∀ k : ℕ, 2 * (bHalfSq (k + 1) * (((k + 1 : ℕ) : ℝ) * w ^ k)) =
        (2 * (k : ℝ) + 1) * (bHalfSq k * w ^ k) := by
      intro k
      have hbf : bHalfSq (k + 1) = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * bHalfSq k := rfl
      rw [hbf]
      have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have hsum_s : Summable (fun k : ℕ => bHalfSq k * w ^ k) := summable_bHalfSq_mul_pow hw
    have hsum_ks : Summable (fun k : ℕ => (k : ℝ) * (bHalfSq k * w ^ k)) := by
      have h := hsum_d.mul_left w
      refine h.congr (fun k => ?_)
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hlhs1 : 2 * (∑' k : ℕ, bHalfSq k * ((k : ℝ) * w ^ (k - 1))) =
        2 * (∑' k : ℕ, (k : ℝ) * (bHalfSq k * w ^ k)) + s w := by
      rw [hshift, ← tsum_mul_left]
      have hfun : (fun k : ℕ => 2 * (bHalfSq (k + 1) * (((k + 1 : ℕ) : ℝ) * w ^ k))) =
          fun k : ℕ => 2 * ((k : ℝ) * (bHalfSq k * w ^ k)) + bHalfSq k * w ^ k := by
        ext k; rw [hrec k]; ring
      rw [hfun, (hsum_ks.mul_left 2).tsum_add hsum_s, tsum_mul_left]
    have hws : w * (∑' k : ℕ, bHalfSq k * ((k : ℝ) * w ^ (k - 1))) =
        ∑' k : ℕ, (k : ℝ) * (bHalfSq k * w ^ k) := by
      rw [← tsum_mul_left]; refine tsum_congr (fun k => ?_)
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    linarith [hlhs1, hws]
  let g : ℝ → ℝ := fun w => Real.sqrt (1 - w) * s w
  have hg_deriv : ∀ w : ℝ, |w| < 1 → HasDerivAt g 0 w := by
    intro w hw
    have h1w : 0 < 1 - w := by linarith [(abs_lt.mp hw).2]
    have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x)) (-(1 / (2 * Real.sqrt (1 - w)))) w := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := by
        simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id w)
      refine (hlin.sqrt h1w.ne').congr_deriv ?_; ring
    have hp := hsq.mul (hs_deriv w hw)
    refine hp.congr_deriv ?_
    have hode_w := hode w hw
    have hsq_ne : Real.sqrt (1 - w) ≠ 0 := (Real.sqrt_pos.mpr h1w).ne'
    have hsq_sq : Real.sqrt (1 - w) ^ 2 = 1 - w := Real.sq_sqrt h1w.le
    set D : ℝ := ∑' k : ℕ, bHalfSq k * ((k : ℝ) * w ^ (k - 1))
    field_simp [hsq_ne]
    rw [← hode_w, hsq_sq]; ring
  have hg_eq : g z = g 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun x hx => (hg_deriv x (abs_lt.mpr hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg_deriv x (abs_lt.mpr hx)).deriv)
      (abs_lt.mp hz) (by norm_num)
  have hg0 : g 0 = 1 := by
    dsimp only [g, s]
    simp only [sub_zero, Real.sqrt_one, one_mul]
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
    simp [bHalfSq]
  have h1z : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have hs_eq : s z = (Real.sqrt (1 - z))⁻¹ := by
    have hne : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
    have hmul : Real.sqrt (1 - z) * s z = 1 := by simpa [g, hg0] using hg_eq
    field_simp [hne]; linarith
  rw [← hs_eq]
  exact (summable_bHalfSq_mul_pow hz).hasSum

@[expose] noncomputable def expHermCoeff (α : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (1 + α))⁻¹ * (-(α / (1 + α))) ^ k * Real.sqrt (bHalfSq k)

theorem hasSum_expHermCoeff {α β ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hρ : ρ ^ 2 ≤ 1) :
    HasSum (fun k : ℕ => expHermCoeff α k * expHermCoeff β k * ρ ^ (2 * k))
      (Real.sqrt ((1 + α) * (1 + β) - ρ ^ 2 * α * β))⁻¹ := by
  have ha1 : 0 < 1 + α := by linarith
  have hb1 : 0 < 1 + β := by linarith
  set z : ℝ := ρ ^ 2 * (α / (1 + α)) * (β / (1 + β))
  have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
  have hu_lt : α / (1 + α) < 1 := (div_lt_one ha1).mpr (by linarith)
  have hv_lt : β / (1 + β) < 1 := (div_lt_one hb1).mpr (by linarith)
  have hz_lt1 : |z| < 1 := by
    rw [abs_of_nonneg hz_nn]; dsimp only [z]
    have hu_nn : 0 ≤ α / (1 + α) := div_nonneg hα ha1.le
    have hv_nn : 0 ≤ β / (1 + β) := div_nonneg hβ hb1.le
    calc ρ ^ 2 * (α / (1 + α)) * (β / (1 + β))
        ≤ 1 * (α / (1 + α)) * (β / (1 + β)) := by gcongr
      _ = (α / (1 + α)) * (β / (1 + β)) := by ring
      _ < 1 * 1 := by nlinarith
      _ = 1 := one_mul 1
  have hterm : ∀ k : ℕ, expHermCoeff α k * expHermCoeff β k * ρ ^ (2 * k) =
      ((Real.sqrt (1 + α))⁻¹ * (Real.sqrt (1 + β))⁻¹) * (bHalfSq k * z ^ k) := by
    intro k; unfold expHermCoeff
    have hsq : Real.sqrt (bHalfSq k) * Real.sqrt (bHalfSq k) = bHalfSq k :=
      Real.mul_self_sqrt (bHalfSq_pos k).le
    have hp : (-(α / (1 + α))) ^ k * (-(β / (1 + β))) ^ k * ρ ^ (2 * k) = z ^ k := by
      dsimp only [z]; rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
    calc (Real.sqrt (1 + α))⁻¹ * (-(α / (1 + α))) ^ k * Real.sqrt (bHalfSq k) *
          ((Real.sqrt (1 + β))⁻¹ * (-(β / (1 + β))) ^ k * Real.sqrt (bHalfSq k)) * ρ ^ (2 * k)
        = ((Real.sqrt (1 + α))⁻¹ * (Real.sqrt (1 + β))⁻¹) *
            ((Real.sqrt (bHalfSq k) * Real.sqrt (bHalfSq k)) *
              ((-(α / (1 + α))) ^ k * (-(β / (1 + β))) ^ k * ρ ^ (2 * k))) := by ring
      _ = _ := by rw [hsq, hp]
  simp_rw [hterm]
  have h := (hasSum_bHalfSq hz_lt1).mul_left ((Real.sqrt (1 + α))⁻¹ * (Real.sqrt (1 + β))⁻¹)
  have heq : (Real.sqrt (1 + α))⁻¹ * (Real.sqrt (1 + β))⁻¹ * (Real.sqrt (1 - z))⁻¹ =
      (Real.sqrt ((1 + α) * (1 + β) - ρ ^ 2 * α * β))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul ha1.le, ← Real.sqrt_mul (mul_pos ha1 hb1).le]
    congr 2; dsimp only [z]; field_simp [ha1.ne', hb1.ne']
  rwa [heq] at h

lemma integral_exp_neg_alpha_mul_stdGaussPdf {α : ℝ} (hα : 0 ≤ α) :
    ∫ x : ℝ, Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x = (Real.sqrt (1 + α))⁻¹ := by
  have h1a : 0 < 1 + α := by linarith
  have hs : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr h1a
  have hfun : (fun x : ℝ => Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x) =
      fun x : ℝ => stdGaussPdf (Real.sqrt (1 + α) * x) := by
    ext x; unfold stdGaussPdf
    rw [mul_pow, Real.sq_sqrt h1a.le,
        show -((1 + α) * x ^ 2 / 2) = -α * x ^ 2 / 2 + -(x ^ 2 / 2) by ring, Real.exp_add]; ring
  rw [hfun, Measure.integral_comp_mul_left stdGaussPdf (Real.sqrt (1 + α)),
      smul_eq_mul, abs_of_pos (inv_pos.mpr hs), integral_stdGaussPdf, mul_one]

lemma integral_exp_neg_alpha_hermite2 {α : ℝ} (hα : 0 ≤ α) :
    ∫ x : ℝ, Real.exp (-α * x ^ 2 / 2) * hermite2 x * stdGaussPdf x = expHermCoeff α 1 := by
  have h1a : 0 < 1 + α := by linarith
  have hs : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr h1a
  have hsq : ∫ x : ℝ, x ^ 2 * (Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x) =
      (1 + α)⁻¹ * (Real.sqrt (1 + α))⁻¹ := by
    have hfun : (fun x : ℝ => x ^ 2 * (Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x)) =
        fun x : ℝ => (1 + α)⁻¹ * ((Real.sqrt (1 + α) * x) ^ 2 * stdGaussPdf (Real.sqrt (1 + α) * x)) := by
      ext x; unfold stdGaussPdf
      rw [mul_pow, Real.sq_sqrt h1a.le]
      rw [show -((1 + α) * x ^ 2 / 2) = -α * x ^ 2 / 2 + -(x ^ 2 / 2) by ring, Real.exp_add]
      field_simp [h1a.ne']
    rw [hfun, integral_const_mul,
        Measure.integral_comp_mul_left (fun y => y ^ 2 * stdGaussPdf y) (Real.sqrt (1 + α)),
        smul_eq_mul, abs_of_pos (inv_pos.mpr hs), gauss_moment_2, mul_one]
  have hint0 : Integrable (fun x : ℝ => Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x) :=
    integrable_stdGaussPdf.mono'
      ((Real.continuous_exp.comp (by fun_prop)).mul stdGaussPdf_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (stdGaussPdf_pos x))]
        exact mul_le_of_le_one_left (stdGaussPdf_pos x).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))))
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * (Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x)) :=
    (integrable_pow_mul_stdGaussPdf 2).mono'
      ((continuous_pow 2).mul ((Real.continuous_exp.comp (by fun_prop)).mul stdGaussPdf_continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (mul_nonneg (Real.exp_pos _).le (stdGaussPdf_pos x).le))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (stdGaussPdf_pos x).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))) (sq_nonneg x)))
  have hrew : (fun x : ℝ => Real.exp (-α * x ^ 2 / 2) * hermite2 x * stdGaussPdf x) =
      fun x : ℝ => (Real.sqrt 2)⁻¹ * (x ^ 2 * (Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x) -
        Real.exp (-α * x ^ 2 / 2) * stdGaussPdf x) := by
    ext x; unfold hermite2; ring
  rw [hrew, integral_const_mul, integral_sub hint2 hint0, hsq, integral_exp_neg_alpha_mul_stdGaussPdf hα]
  unfold expHermCoeff
  have hbf1 : bHalfSq 1 = 1 / 2 := by simp [bHalfSq]
  change (Real.sqrt 2)⁻¹ * ((1 + α)⁻¹ * (Real.sqrt (1 + α))⁻¹ - (Real.sqrt (1 + α))⁻¹) =
      (Real.sqrt (1 + α))⁻¹ * (-(α / (1 + α))) ^ 1 * Real.sqrt (bHalfSq 1)
  rw [pow_one, hbf1, one_div, Real.sqrt_inv]
  field_simp [h1a.ne', hs.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring

theorem integral_2d_exp_neg_alpha_beta {α β ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hρ : ρ ^ 2 ≤ 1) :
    ∫ x : ℝ, (∫ y : ℝ, Real.exp (-α * x ^ 2 / 2) *
        Real.exp (-β * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y) *
        stdGaussPdf x =
      (Real.sqrt ((1 + α) * (1 + β) - ρ ^ 2 * α * β))⁻¹ := by
  have h1r : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr hρ
  set s : ℝ := Real.sqrt (1 - ρ ^ 2)
  set A : ℝ := 1 + β * (1 - ρ ^ 2)
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, Real.exp (-β * (ρ * x + s * y) ^ 2 / 2) * stdGaussPdf y =
        (Real.sqrt A)⁻¹ * Real.exp (-(β * ρ ^ 2 / A) * x ^ 2 / 2) := by
    intro x
    set μ : ℝ := β * ρ * s * x / A
    have hcomp : ∀ y : ℝ,
        -β * (ρ * x + s * y) ^ 2 / 2 + -(y ^ 2) / 2 =
          -(β * ρ ^ 2 / A) * x ^ 2 / 2 + -(A * (y + μ) ^ 2) / 2 := by
      intro y; dsimp only [μ, A, s]
      have hs2 : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1r
      field_simp [hA_pos.ne']
      ring_nf; rw [hs2]; ring
    have hfun : (fun y : ℝ => Real.exp (-β * (ρ * x + s * y) ^ 2 / 2) * stdGaussPdf y) =
        fun y : ℝ => Real.exp (-(β * ρ ^ 2 / A) * x ^ 2 / 2) * stdGaussPdf (Real.sqrt A * (y + μ)) := by
      ext y; unfold stdGaussPdf
      rw [mul_pow, Real.sq_sqrt hA_pos.le]
      calc Real.exp (-β * (ρ * x + s * y) ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)))
          = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-β * (ρ * x + s * y) ^ 2 / 2 + -y ^ 2 / 2) := by
              rw [show -(y ^ 2 / 2) = -y ^ 2 / 2 by ring, Real.exp_add]; ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(β * ρ ^ 2 / A) * x ^ 2 / 2 + -(A * (y + μ) ^ 2) / 2) := by
              rw [hcomp y]
        _ = _ := by rw [Real.exp_add]; ring
    rw [hfun, integral_const_mul,
        integral_add_right_eq_self (fun u : ℝ => stdGaussPdf (Real.sqrt A * u)) μ,
        Measure.integral_comp_mul_left stdGaussPdf (Real.sqrt A),
        smul_eq_mul, abs_of_pos (inv_pos.mpr hsA_pos), integral_stdGaussPdf, mul_one, mul_comm]
  have hstep : ∀ x : ℝ,
      (∫ y : ℝ, Real.exp (-α * x ^ 2 / 2) *
          Real.exp (-β * (ρ * x + s * y) ^ 2 / 2) * stdGaussPdf y) * stdGaussPdf x =
        (Real.sqrt A)⁻¹ * (Real.exp (-(α + β * ρ ^ 2 / A) * x ^ 2 / 2) * stdGaussPdf x) := by
    intro x
    have hpull : (fun y : ℝ => Real.exp (-α * x ^ 2 / 2) *
          Real.exp (-β * (ρ * x + s * y) ^ 2 / 2) * stdGaussPdf y) =
        fun y : ℝ => Real.exp (-α * x ^ 2 / 2) *
          (Real.exp (-β * (ρ * x + s * y) ^ 2 / 2) * stdGaussPdf y) := by ext y; ring
    rw [hpull, integral_const_mul, hinner x]
    rw [show -(α + β * ρ ^ 2 / A) * x ^ 2 / 2 = -α * x ^ 2 / 2 + -(β * ρ ^ 2 / A) * x ^ 2 / 2 by ring,
        Real.exp_add]; ring
  simp_rw [hstep, integral_const_mul]
  have hcoeff_nn : 0 ≤ α + β * ρ ^ 2 / A := by positivity
  rw [integral_exp_neg_alpha_mul_stdGaussPdf hcoeff_nn, ← mul_inv, ← Real.sqrt_mul hA_pos.le]
  congr 2; dsimp only [A]; field_simp [hA_pos.ne']; ring

lemma integrable_mul_stdGaussPdf_of_bounded {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : Integrable (fun x : ℝ => f x * stdGaussPdf x) :=
  (integrable_stdGaussPdf.const_mul M).mono'
    (hf.mul stdGaussPdf_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
      exact mul_le_mul_of_nonneg_right (hM x) (stdGaussPdf_pos x).le))

@[expose] noncomputable def gaussExpPoly {d : ℕ} (w : Fin (d + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (d + 1), w m * Real.exp (-(m : ℝ) * x ^ 2 / 2)

@[expose] noncomputable def gaussExpCoeff {d : ℕ} (w : Fin (d + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin (d + 1), w m * expHermCoeff (m : ℝ) k

lemma gaussExpPoly_abs_le {d : ℕ} (w : Fin (d + 1) → ℝ) (x : ℝ) :
    |gaussExpPoly w x| ≤ ∑ m : Fin (d + 1), |w m| := by
  unfold gaussExpPoly
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) m]))

lemma gaussExpPoly_continuous {d : ℕ} (w : Fin (d + 1) → ℝ) : Continuous (gaussExpPoly w) := by
  unfold gaussExpPoly
  fun_prop

theorem hasSum_gaussExpPoly_cov {d₁ d₂ : ℕ} (w₁ : Fin (d₁ + 1) → ℝ) (w₂ : Fin (d₂ + 1) → ℝ)
    {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    HasSum (fun k : ℕ => gaussExpCoeff w₁ k * gaussExpCoeff w₂ k * ρ ^ (2 * k))
      (∫ x : ℝ, (∫ y : ℝ, gaussExpPoly w₁ x *
          gaussExpPoly w₂ (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x) := by
  have hsum_pair : ∀ (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)),
      HasSum (fun k : ℕ => (w₁ i * expHermCoeff (i : ℝ) k) * (w₂ j * expHermCoeff (j : ℝ) k) * ρ ^ (2 * k))
        (w₁ i * w₂ j * (Real.sqrt ((1 + (i : ℝ)) * (1 + (j : ℝ)) - ρ ^ 2 * (i : ℝ) * (j : ℝ)))⁻¹) := by
    intro i j
    have h := (hasSum_expHermCoeff (Nat.cast_nonneg i) (Nat.cast_nonneg j) hρ).mul_left (w₁ i * w₂ j)
    refine h.congr_fun (fun k => by ring)
  have htot := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => hsum_pair i j))
  have hlhs : (fun k : ℕ => ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
      (w₁ i * expHermCoeff (i : ℝ) k) * (w₂ j * expHermCoeff (j : ℝ) k) * ρ ^ (2 * k)) =
      fun k : ℕ => gaussExpCoeff w₁ k * gaussExpCoeff w₂ k * ρ ^ (2 * k) := by
    ext k; unfold gaussExpCoeff
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hlhs] at htot
  have hrhs_eq :
      (∫ x : ℝ, (∫ y : ℝ, gaussExpPoly w₁ x *
          gaussExpPoly w₂ (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x) =
      ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
        w₁ i * w₂ j * (Real.sqrt ((1 + (i : ℝ)) * (1 + (j : ℝ)) - ρ ^ 2 * (i : ℝ) * (j : ℝ)))⁻¹ := by
    have hinner : ∀ x : ℝ,
        (∫ y : ℝ, gaussExpPoly w₁ x *
            gaussExpPoly w₂ (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x =
        ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
          w₁ i * w₂ j * ((∫ y : ℝ, Real.exp (-(i : ℝ) * x ^ 2 / 2) *
            Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y) *
            stdGaussPdf x) := by
      intro x
      unfold gaussExpPoly
      have hexp : (fun y : ℝ => (∑ i : Fin (d₁ + 1), w₁ i * Real.exp (-(i : ℝ) * x ^ 2 / 2)) *
            (∑ j : Fin (d₂ + 1), w₂ j * Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2)) *
            stdGaussPdf y) =
          fun y : ℝ => ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
            (w₁ i * w₂ j) * (Real.exp (-(i : ℝ) * x ^ 2 / 2) *
              Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y) := by
        ext y; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hexp, integral_sum_finset _ (fun i _ => integrable_sum_finset _ (fun j _ => by
            refine (integrable_stdGaussPdf.const_mul |w₁ i * w₂ j|).mono' ?_ (Filter.Eventually.of_forall (fun y => ?_))
            · exact (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul stdGaussPdf_continuous)).aestronglyMeasurable
            · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (stdGaussPdf_pos y)]
              have he1 : Real.exp (-(i : ℝ) * x ^ 2 / 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) i])
              have he2 : Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ρ * x + Real.sqrt (1 - ρ ^ 2) * y), Nat.cast_nonneg (α := ℝ) j])
              have hprod : Real.exp (-(i : ℝ) * x ^ 2 / 2) *
                  Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) ≤ 1 := by
                nlinarith [he1, he2, Real.exp_pos (-(i : ℝ) * x ^ 2 / 2), Real.exp_pos (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2)]
              have hw_nn : 0 ≤ |w₁ i| * |w₂ j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              exact mul_le_mul_of_nonneg_left (by nlinarith [stdGaussPdf_pos y, hprod]) hw_nn))]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_sum_finset _ (fun j _ => by
            refine (integrable_stdGaussPdf.const_mul |w₁ i * w₂ j|).mono' ?_ (Filter.Eventually.of_forall (fun y => ?_))
            · exact (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul stdGaussPdf_continuous)).aestronglyMeasurable
            · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (stdGaussPdf_pos y)]
              have he1 : Real.exp (-(i : ℝ) * x ^ 2 / 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) i])
              have he2 : Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ρ * x + Real.sqrt (1 - ρ ^ 2) * y), Nat.cast_nonneg (α := ℝ) j])
              have hprod : Real.exp (-(i : ℝ) * x ^ 2 / 2) *
                  Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) ≤ 1 := by
                nlinarith [he1, he2, Real.exp_pos (-(i : ℝ) * x ^ 2 / 2), Real.exp_pos (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2)]
              have hw_nn : 0 ≤ |w₁ i| * |w₂ j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              exact mul_le_mul_of_nonneg_left (by nlinarith [stdGaussPdf_pos y, hprod]) hw_nn)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_const_mul]; ring
    have hint_ij : ∀ (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)),
        Integrable (fun x : ℝ => w₁ i * w₂ j *
          ((∫ y : ℝ, Real.exp (-(i : ℝ) * x ^ 2 / 2) *
            Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y) *
            stdGaussPdf x)) := by
      intro i j
      refine (integrable_stdGaussPdf.const_mul |w₁ i * w₂ j|).mono' ?_ (Filter.Eventually.of_forall (fun x => ?_))
      · have hcont_x : Continuous (fun x : ℝ =>
            ∫ y : ℝ, Real.exp (-(i : ℝ) * x ^ 2 / 2) *
              Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y) := by
          refine continuous_of_dominated (bound := stdGaussPdf) ?_ ?_ integrable_stdGaussPdf ?_
          · intro x; exact ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul stdGaussPdf_continuous).aestronglyMeasurable
          · intro x; refine Filter.Eventually.of_forall (fun y => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
                abs_of_pos (stdGaussPdf_pos y)]
            have he1 : Real.exp (-(i : ℝ) * x ^ 2 / 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) i])
            have he2 : Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ρ * x + Real.sqrt (1 - ρ ^ 2) * y), Nat.cast_nonneg (α := ℝ) j])
            calc Real.exp (-(i : ℝ) * x ^ 2 / 2) *
                    Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y
                ≤ 1 * 1 * stdGaussPdf y := mul_le_mul_of_nonneg_right
                    (mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one) (stdGaussPdf_pos y).le
              _ = stdGaussPdf y := by ring
          · refine Filter.Eventually.of_forall (fun y => ?_)
            exact ((Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_exp.comp (by fun_prop))).mul continuous_const
        exact (continuous_const.mul (hcont_x.mul stdGaussPdf_continuous)).aestronglyMeasurable
      · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
        have hle1 : |∫ y : ℝ, Real.exp (-(i : ℝ) * x ^ 2 / 2) *
            Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y| ≤ 1 := by
          calc |∫ y : ℝ, _|
              ≤ ∫ y : ℝ, |Real.exp (-(i : ℝ) * x ^ 2 / 2) *
                  Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y : ℝ, stdGaussPdf y := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
                  integrable_stdGaussPdf (Filter.Eventually.of_forall (fun y => ?_))
                dsimp only
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
                    abs_of_pos (stdGaussPdf_pos y)]
                have he1 : Real.exp (-(i : ℝ) * x ^ 2 / 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) i])
                have he2 : Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ρ * x + Real.sqrt (1 - ρ ^ 2) * y), Nat.cast_nonneg (α := ℝ) j])
                calc Real.exp (-(i : ℝ) * x ^ 2 / 2) *
                        Real.exp (-(j : ℝ) * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 / 2) * stdGaussPdf y
                    ≤ 1 * 1 * stdGaussPdf y := mul_le_mul_of_nonneg_right
                        (mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one) (stdGaussPdf_pos y).le
                  _ = stdGaussPdf y := by ring
            _ = 1 := integral_stdGaussPdf
        have hw_nn : 0 ≤ |w₁ i| * |w₂ j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (by nlinarith [hle1, stdGaussPdf_pos x]) hw_nn
    simp_rw [hinner]
    rw [integral_sum_finset _ (fun i _ => integrable_sum_finset _ (fun j _ => hint_ij i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_sum_finset _ (fun j _ => hint_ij i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, integral_2d_exp_neg_alpha_beta (Nat.cast_nonneg i) (Nat.cast_nonneg j) hρ]
  rwa [← hrhs_eq] at htot

private lemma tsum_rho4_cauchy {a1 a2 : ℕ → ℝ} {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (hs1_sq : Summable (fun k : ℕ => a1 k ^ 2))
    (hs2_sq : Summable (fun k : ℕ => a2 k ^ 2)) :
    |∑' k : ℕ, a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2))| ≤
      ρ ^ 4 * Real.sqrt ((∑' k : ℕ, a1 (k + 2) ^ 2) * (∑' k : ℕ, a2 (k + 2) ^ 2)) := by
  have ht1 : Summable (fun k : ℕ => a1 (k + 2) ^ 2) := (summable_nat_add_iff 2).mpr hs1_sq
  have ht2 : Summable (fun k : ℕ => a2 (k + 2) ^ 2) := (summable_nat_add_iff 2).mpr hs2_sq
  have hprod_sum : Summable (fun k : ℕ => |a1 (k + 2) * a2 (k + 2)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by
        rw [abs_mul]
        have := sq_nonneg (|a1 (k + 2)| - |a2 (k + 2)|)
        rw [sub_sq, sq_abs, sq_abs] at this; linarith)
      ((ht1.add ht2).mul_left (1 / 2))
  have hcs_fin : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, |a1 (k + 2) * a2 (k + 2)|) ≤
        Real.sqrt ((∑' k : ℕ, a1 (k + 2) ^ 2) * (∑' k : ℕ, a2 (k + 2) ^ 2)) := by
    intro N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k => |a1 (k + 2)|) (fun k => |a2 (k + 2)|)
    have h1 : ∑ k ∈ Finset.range N, |a1 (k + 2)| ^ 2 ≤ ∑' k : ℕ, a1 (k + 2) ^ 2 := by
      simp_rw [sq_abs]
      exact ht1.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
    have h2 : ∑ k ∈ Finset.range N, |a2 (k + 2)| ^ 2 ≤ ∑' k : ℕ, a2 (k + 2) ^ 2 := by
      simp_rw [sq_abs]
      exact ht2.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
    have hmul : (∑ k ∈ Finset.range N, |a1 (k + 2) * a2 (k + 2)|) ^ 2 ≤
        (∑' k : ℕ, a1 (k + 2) ^ 2) * (∑' k : ℕ, a2 (k + 2) ^ 2) := by
      have : ∑ k ∈ Finset.range N, |a1 (k + 2) * a2 (k + 2)| =
          ∑ k ∈ Finset.range N, |a1 (k + 2)| * |a2 (k + 2)| :=
        Finset.sum_congr rfl (fun k _ => abs_mul _ _)
      rw [this]
      exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (tsum_nonneg (fun _ => sq_nonneg _)))
    exact (Real.le_sqrt (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (mul_nonneg (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _)))).mpr hmul
  have hcs_inf : ∑' k : ℕ, |a1 (k + 2) * a2 (k + 2)| ≤
      Real.sqrt ((∑' k : ℕ, a1 (k + 2) ^ 2) * (∑' k : ℕ, a2 (k + 2) ^ 2)) :=
    hprod_sum.tsum_le_of_sum_range_le hcs_fin
  have hrho_pow : ∀ k : ℕ, |ρ ^ (2 * (k + 2))| ≤ ρ ^ 4 := by
    intro k
    rw [pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg ρ) _), pow_add]
    have h4 : (ρ ^ 2) ^ 2 = ρ ^ 4 := by ring
    rw [h4]
    calc (ρ ^ 2) ^ k * ρ ^ 4 ≤ 1 * ρ ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg ρ) hρ) (by positivity)
      _ = ρ ^ 4 := one_mul _
  have hsum_term : Summable (fun k : ℕ => ρ ^ 4 * |a1 (k + 2) * a2 (k + 2)|) :=
    hprod_sum.mul_left (ρ ^ 4)
  have hnorm_summable : Summable (fun k : ℕ => ‖a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2))‖) :=
    hsum_term.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm (ρ ^ 4)]
      exact mul_le_mul_of_nonneg_left (hrho_pow k) (abs_nonneg _))
  have h1 : |∑' k : ℕ, a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2))| ≤
      ∑' k : ℕ, |a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summable
  have h2 : ∑' k : ℕ, |a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2))| ≤
      ∑' k : ℕ, ρ ^ 4 * |a1 (k + 2) * a2 (k + 2)| :=
    Summable.tsum_le_tsum (fun k => by
        rw [abs_mul, mul_comm (ρ ^ 4)]
        exact mul_le_mul_of_nonneg_left (hrho_pow k) (abs_nonneg _))
      (by simpa only [Real.norm_eq_abs] using hnorm_summable) hsum_term
  have hnorm_le := h1.trans h2
  rw [tsum_mul_left] at hnorm_le
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left hcs_inf (by positivity))

theorem mehler_even_finitesum_cov_le_rho4 {d₁ d₂ : ℕ}
    (w₁ : Fin (d₁ + 1) → ℝ) (w₂ : Fin (d₂ + 1) → ℝ) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    let a1 := gaussExpCoeff w₁
    let a2 := gaussExpCoeff w₂
    |∑' k : ℕ, a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2))| ≤
      ρ ^ 4 * Real.sqrt ((∑' k : ℕ, a1 (k + 2) ^ 2) * (∑' k : ℕ, a2 (k + 2) ^ 2)) := by
  have hs1_sq : Summable (fun k : ℕ => gaussExpCoeff w₁ k ^ 2) := by
    have h := (hasSum_gaussExpPoly_cov w₁ w₁ (ρ := 1) (by norm_num)).summable
    exact h.congr (fun k => by ring)
  have hs2_sq : Summable (fun k : ℕ => gaussExpCoeff w₂ k ^ 2) := by
    have h := (hasSum_gaussExpPoly_cov w₂ w₂ (ρ := 1) (by norm_num)).summable
    exact h.congr (fun k => by ring)
  exact tsum_rho4_cauchy hρ hs1_sq hs2_sq


lemma gauss_cauchy_schwarz {f g : ℝ → ℝ}
    (hff : Integrable (fun x : ℝ => f x ^ 2 * stdGaussPdf x))
    (hgg : Integrable (fun x : ℝ => g x ^ 2 * stdGaussPdf x))
    (hfg : Integrable (fun x : ℝ => f x * g x * stdGaussPdf x)) :
    (∫ x : ℝ, f x * g x * stdGaussPdf x) ^ 2 ≤
      (∫ x : ℝ, f x ^ 2 * stdGaussPdf x) * (∫ x : ℝ, g x ^ 2 * stdGaussPdf x) := by
  set A := ∫ x : ℝ, f x ^ 2 * stdGaussPdf x
  set B := ∫ x : ℝ, f x * g x * stdGaussPdf x
  set C := ∫ x : ℝ, g x ^ 2 * stdGaussPdf x
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hnn : 0 ≤ ∫ x : ℝ, (f x + t * g x) ^ 2 * stdGaussPdf x :=
      integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le)
    have hexp : (fun x : ℝ => (f x + t * g x) ^ 2 * stdGaussPdf x) =
        fun x : ℝ => (f x ^ 2 * stdGaussPdf x + (2 * t) * (f x * g x * stdGaussPdf x)) +
          t ^ 2 * (g x ^ 2 * stdGaussPdf x) := by ext x; ring
    rw [hexp, integral_add (iAdd hff (hfg.const_mul (2 * t))) (hgg.const_mul (t ^ 2)),
        integral_add hff (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    linarith
  by_cases hC : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have := hq (-(A + 1) / (2 * B))
      rw [hC] at this
      have hmul : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hne]
      linarith
    rw [hB0, hC]; norm_num
  · have hC_pos : 0 < C := lt_of_le_of_ne
      (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le)) (Ne.symm hC)
    have := hq (-B / C)
    have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hC_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

lemma hasSum_gaussExpPoly_sq {d : ℕ} (w : Fin (d + 1) → ℝ) :
    HasSum (fun k : ℕ => gaussExpCoeff w k ^ 2)
      (∫ x : ℝ, gaussExpPoly w x ^ 2 * stdGaussPdf x) := by
  have h := hasSum_gaussExpPoly_cov w w (ρ := 1) (by norm_num)
  have hlhs : (fun k : ℕ => gaussExpCoeff w k * gaussExpCoeff w k * (1 : ℝ) ^ (2 * k)) =
      fun k : ℕ => gaussExpCoeff w k ^ 2 := by ext k; ring
  have hrhs : (∫ x : ℝ, (∫ y : ℝ, gaussExpPoly w x *
        gaussExpPoly w ((1 : ℝ) * x + Real.sqrt (1 - (1 : ℝ) ^ 2) * y) * stdGaussPdf y) *
        stdGaussPdf x) = ∫ x : ℝ, gaussExpPoly w x ^ 2 * stdGaussPdf x := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [one_mul, one_pow, sub_self, Real.sqrt_zero, zero_mul, add_zero]
    rw [integral_const_mul, integral_stdGaussPdf, mul_one]; ring
  rw [hlhs, hrhs] at h; exact h

lemma gaussExpCoeff_zero {d : ℕ} (w : Fin (d + 1) → ℝ) :
    gaussExpCoeff w 0 = ∫ x : ℝ, gaussExpPoly w x * stdGaussPdf x := by
  unfold gaussExpCoeff gaussExpPoly
  have hrew : (fun x : ℝ => (∑ m : Fin (d + 1), w m * Real.exp (-(m : ℝ) * x ^ 2 / 2)) * stdGaussPdf x) =
      fun x : ℝ => ∑ m : Fin (d + 1), w m * (Real.exp (-(m : ℝ) * x ^ 2 / 2) * stdGaussPdf x) := by
    ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hint : ∀ m : Fin (d + 1),
      Integrable (fun x : ℝ => w m * (Real.exp (-(m : ℝ) * x ^ 2 / 2) * stdGaussPdf x)) := fun m => by
    have hm : Integrable (fun x : ℝ => Real.exp (-(m : ℝ) * x ^ 2 / 2) * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded
        (f := fun x : ℝ => Real.exp (-(m : ℝ) * x ^ 2 / 2))
        (Real.continuous_exp.comp (by fun_prop))
        (M := 1)
        (fun x => by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) m]))
    exact hm.const_mul (w m)
  rw [hrew, integral_sum_finset _ (fun m _ => hint m)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_const_mul, integral_exp_neg_alpha_mul_stdGaussPdf (Nat.cast_nonneg m)]
  simp [expHermCoeff, bHalfSq]

lemma gaussExpCoeff_one {d : ℕ} (w : Fin (d + 1) → ℝ) :
    gaussExpCoeff w 1 = ∫ x : ℝ, gaussExpPoly w x * hermite2 x * stdGaussPdf x := by
  unfold gaussExpCoeff gaussExpPoly
  have hint_m : ∀ m : Fin (d + 1),
      Integrable (fun x : ℝ => w m * (Real.exp (-(m : ℝ) * x ^ 2 / 2) * hermite2 x * stdGaussPdf x)) := by
    intro m
    have hdom : Integrable (fun x : ℝ => |hermite2 x| * stdGaussPdf x) := by
      have hi2 := integrable_pow_mul_stdGaussPdf 2
      have hi0 := integrable_stdGaussPdf
      refine ((iAdd hi2 hi0).const_mul (Real.sqrt 2)⁻¹).mono'
        ((by unfold hermite2; fun_prop : Continuous (fun x => |hermite2 x|)).mul stdGaussPdf_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (stdGaussPdf_pos x).le)]
      unfold hermite2
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), div_eq_inv_mul]
      have habs : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
        calc |x ^ 2 - 1| ≤ |x ^ 2| + |(1 : ℝ)| := abs_sub _ _
          _ = x ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg x), abs_one]
      have hs : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left habs hs.le
      nlinarith [stdGaussPdf_pos x]
    refine (hdom.const_mul |w m|).mono'
      ((continuous_const.mul (((Real.continuous_exp.comp (by fun_prop)).mul (by unfold hermite2; fun_prop)).mul stdGaussPdf_continuous))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (stdGaussPdf_pos x)]
    have he : Real.exp (-(m : ℝ) * x ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) m])
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) he) (stdGaussPdf_pos x).le)
      (abs_nonneg _)
  have hrew : (fun x : ℝ => (∑ m : Fin (d + 1), w m * Real.exp (-(m : ℝ) * x ^ 2 / 2)) * hermite2 x * stdGaussPdf x) =
      fun x : ℝ => ∑ m : Fin (d + 1), w m * (Real.exp (-(m : ℝ) * x ^ 2 / 2) * hermite2 x * stdGaussPdf x) := by
    ext x; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hrew, integral_sum_finset _ (fun m _ => hint_m m)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_const_mul, integral_exp_neg_alpha_hermite2 (Nat.cast_nonneg m)]

lemma integral_2d_gauss_swap {g : ℝ → ℝ → ℝ} {M ρ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (hg_cont : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (hg_bd : ∀ x u, |g x u| ≤ M * (1 + x ^ 2) * (1 + u ^ 2))
    (hM : 0 ≤ M) (heven : ∀ x u, g (-x) (-u) = g x u) :
    ∫ x : ℝ, (∫ y : ℝ, g x (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x =
      ∫ u : ℝ, (∫ v : ℝ, g (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) u * stdGaussPdf v) * stdGaussPdf u := by
  set s := Real.sqrt (1 - ρ ^ 2)
  by_cases hs0 : s = 0
  · have hρ2 : ρ ^ 2 = 1 := by
      have : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
      rw [hs0] at this; linarith
    have hρ_eq : ρ = 1 ∨ ρ = -1 := sq_eq_one_iff.mp hρ2
    simp only [hs0, zero_mul, add_zero, integral_const_mul, integral_stdGaussPdf, mul_one]
    rcases hρ_eq with rfl | rfl
    · simp
    · simp only [neg_one_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      have := heven x (-x); simp only [neg_neg] at this; rw [← this]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
    have hker_sym : ∀ x u : ℝ,
        stdGaussPdf ((u - ρ * x) / s) * stdGaussPdf x =
          stdGaussPdf ((x - ρ * u) / s) * stdGaussPdf u := by
      intro x u; unfold stdGaussPdf
      have harg : -(((u - ρ * x) / s) ^ 2 / 2) + -(x ^ 2 / 2) =
          -(((x - ρ * u) / s) ^ 2 / 2) + -(u ^ 2 / 2) := by
        field_simp [hs_pos.ne']; ring_nf; rw [hs2]; ring
      calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((u - ρ * x) / s) ^ 2 / 2))) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
          = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
              Real.exp (-(((u - ρ * x) / s) ^ 2 / 2) + -(x ^ 2 / 2)) := by
              rw [Real.exp_add]; ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
              Real.exp (-(((x - ρ * u) / s) ^ 2 / 2) + -(u ^ 2 / 2)) := by rw [harg]
        _ = _ := by rw [Real.exp_add]; ring
    have hchg : ∀ (f : ℝ → ℝ) (a : ℝ),
        ∫ y : ℝ, f (ρ * a + s * y) * stdGaussPdf y =
          s⁻¹ * ∫ u : ℝ, f u * stdGaussPdf ((u - ρ * a) / s) := by
      intro f a
      have h1 : (fun y : ℝ => f (ρ * a + s * y) * stdGaussPdf y) =
          fun y : ℝ => f (s * (y + ρ * a / s)) * stdGaussPdf ((s * (y + ρ * a / s) - ρ * a) / s) := by
        ext y; congr 1
        · congr 1; field_simp [hs_pos.ne']; ring
        · congr 1; field_simp [hs_pos.ne']; ring
      rw [h1, integral_add_right_eq_self (fun z => f (s * z) * stdGaussPdf ((s * z - ρ * a) / s)) (ρ * a / s),
          Measure.integral_comp_mul_left (fun u => f u * stdGaussPdf ((u - ρ * a) / s)) s,
          smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        s⁻¹ * (g p.1 p.2 * (stdGaussPdf ((p.2 - ρ * p.1) / s) * stdGaussPdf p.1))) (volume.prod volume) := by
      have hdom2 : Integrable (fun p : ℝ × ℝ =>
          (2 * M * (1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1) *
            ((1 + ((p.2 - ρ * p.1) / s) ^ 2) * (s⁻¹ * stdGaussPdf ((p.2 - ρ * p.1) / s)))) (volume.prod volume) := by
        have hint_x : Integrable (fun x : ℝ => 2 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) := by
          have h0 := integrable_stdGaussPdf
          have h2 := integrable_pow_mul_stdGaussPdf 2
          have h4 := integrable_pow_mul_stdGaussPdf 4
          refine ((iAdd (iAdd h0 (h2.const_mul 2)) h4).const_mul (2 * M)).congr (Filter.Eventually.of_forall (fun x => by ring))
        have hint_y : Integrable (fun y : ℝ => (1 + y ^ 2) * stdGaussPdf y) :=
          (iAdd integrable_stdGaussPdf (integrable_pow_mul_stdGaussPdf 2)).congr (Filter.Eventually.of_forall (fun y => by ring))
        have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            (2 * M * (1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1) *
              ((1 + ((p.2 - ρ * p.1) / s) ^ 2) * (s⁻¹ * stdGaussPdf ((p.2 - ρ * p.1) / s)))) (volume.prod volume) := by
          refine Continuous.aestronglyMeasurable ?_
          have hc1 : Continuous (fun p : ℝ × ℝ => stdGaussPdf p.1) := stdGaussPdf_continuous.comp continuous_fst
          have hc : Continuous (fun p : ℝ × ℝ => stdGaussPdf ((p.2 - ρ * p.1) / s)) :=
            stdGaussPdf_continuous.comp (by fun_prop)
          exact ((by fun_prop : Continuous (fun p : ℝ × ℝ => 2 * M * (1 + p.1 ^ 2) ^ 2)).mul hc1).mul
            ((by fun_prop : Continuous (fun p : ℝ × ℝ => 1 + ((p.2 - ρ * p.1) / s) ^ 2)).mul (continuous_const.mul hc))
        refine (integrable_prod_iff hmeas).mpr ⟨Filter.Eventually.of_forall (fun x => ?_), ?_⟩
        · have hcy := (hint_y.comp_mul_left' (inv_ne_zero hs_pos.ne')).comp_sub_right (ρ * x)
          rw [show (fun y : ℝ => (2 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
              ((1 + ((y - ρ * x) / s) ^ 2) * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s)))) =
              fun y : ℝ => (2 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
                (s⁻¹ * ((1 + (s⁻¹ * (y - ρ * x)) ^ 2) * stdGaussPdf (s⁻¹ * (y - ρ * x)))) by ext y; rw [div_eq_inv_mul]; ring]
          exact (hcy.const_mul s⁻¹).const_mul _
        · have hiy_eq : ∀ x : ℝ, ∫ y : ℝ,
              ‖(2 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
                ((1 + ((y - ρ * x) / s) ^ 2) * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s)))‖ =
              (2 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) * ∫ u : ℝ, (1 + u ^ 2) * stdGaussPdf u := by
            intro x
            have hnn : ∀ y : ℝ, 0 ≤ (2 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
                ((1 + ((y - ρ * x) / s) ^ 2) * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s))) := fun y => by
              have := stdGaussPdf_pos x; have := stdGaussPdf_pos ((y - ρ * x) / s); positivity
            simp_rw [Real.norm_of_nonneg (hnn _), integral_const_mul]
            congr 1
            rw [show (fun y : ℝ => (1 + ((y - ρ * x) / s) ^ 2) * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s))) =
                fun y : ℝ => s⁻¹ * ((fun z => (1 + (s⁻¹ * z) ^ 2) * stdGaussPdf (s⁻¹ * z)) (y - ρ * x)) by
                  ext y; rw [div_eq_inv_mul]; ring,
                integral_const_mul,
                integral_sub_right_eq_self (fun z => (1 + (s⁻¹ * z) ^ 2) * stdGaussPdf (s⁻¹ * z)) (ρ * x),
                Measure.integral_comp_mul_left (fun u => (1 + u ^ 2) * stdGaussPdf u) s⁻¹,
                smul_eq_mul, inv_inv, abs_of_pos hs_pos, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
          refine (hint_x.mul_const (∫ u : ℝ, (1 + u ^ 2) * stdGaussPdf u)).congr ?_
          exact Filter.Eventually.of_forall (fun x => (hiy_eq x).symm)
      refine hdom2.mono' ?_ (Filter.Eventually.of_forall (fun p => ?_))
      · exact (continuous_const.mul (hg_cont.mul ((stdGaussPdf_continuous.comp (by fun_prop)).mul
          (stdGaussPdf_continuous.comp continuous_fst)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos),
            abs_of_pos (stdGaussPdf_pos _), abs_of_pos (stdGaussPdf_pos _)]
        set w := (p.2 - ρ * p.1) / s
        have hu2 : 1 + p.2 ^ 2 ≤ 2 * (1 + p.1 ^ 2) * (1 + w ^ 2) := by
          have heq : p.2 = ρ * p.1 + s * w := by dsimp only [w]; field_simp [hs_pos.ne']; ring
          have hsq : p.2 ^ 2 ≤ 2 * (ρ ^ 2 * p.1 ^ 2 + s ^ 2 * w ^ 2) := by
            rw [heq]; nlinarith [sq_nonneg (ρ * p.1 - s * w)]
          have hs2_le : s ^ 2 ≤ 1 := by rw [hs2]; nlinarith [sq_nonneg ρ]
          have h1 : ρ ^ 2 * p.1 ^ 2 ≤ p.1 ^ 2 := mul_le_of_le_one_left (sq_nonneg p.1) hρ
          have h2 : s ^ 2 * w ^ 2 ≤ w ^ 2 := mul_le_of_le_one_left (sq_nonneg w) hs2_le
          nlinarith [sq_nonneg p.1, sq_nonneg w, mul_nonneg (sq_nonneg p.1) (sq_nonneg w)]
        have hb := hg_bd p.1 p.2
        have hmul := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ M * (1 + p.1 ^ 2) by positivity)
        have hgb : |g p.1 p.2| ≤ 2 * M * (1 + p.1 ^ 2) ^ 2 * (1 + w ^ 2) := by nlinarith
        have hfac : 0 ≤ s⁻¹ * (stdGaussPdf w * stdGaussPdf p.1) :=
          mul_nonneg (inv_pos.mpr hs_pos).le (mul_nonneg (stdGaussPdf_pos w).le (stdGaussPdf_pos p.1).le)
        calc s⁻¹ * (|g p.1 p.2| * (stdGaussPdf w * stdGaussPdf p.1))
            = |g p.1 p.2| * (s⁻¹ * (stdGaussPdf w * stdGaussPdf p.1)) := by ring
          _ ≤ (2 * M * (1 + p.1 ^ 2) ^ 2 * (1 + w ^ 2)) * (s⁻¹ * (stdGaussPdf w * stdGaussPdf p.1)) :=
              mul_le_mul_of_nonneg_right hgb hfac
          _ = 2 * M * (1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1 * ((1 + w ^ 2) * (s⁻¹ * stdGaussPdf w)) := by ring
    have hL : ∫ x : ℝ, (∫ y : ℝ, g x (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
        ∫ x : ℝ, ∫ u : ℝ, s⁻¹ * (g x u * (stdGaussPdf ((u - ρ * x) / s) * stdGaussPdf x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only; rw [hchg (fun u => g x u) x, mul_assoc, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun u => by ring))
    have hR : ∫ u : ℝ, (∫ v : ℝ, g (ρ * u + s * v) u * stdGaussPdf v) * stdGaussPdf u =
        ∫ u : ℝ, ∫ x : ℝ, s⁻¹ * (g x u * (stdGaussPdf ((x - ρ * u) / s) * stdGaussPdf u)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
      dsimp only; rw [hchg (fun x => g x u) u, mul_assoc, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    rw [hL, hR, integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u =>
      integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))))
    dsimp only; rw [hker_sym x u]

lemma integral_2d_gauss_marginal_snd {f : ℝ → ℝ} {M ρ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (hf_cont : Continuous f) (hf_bd : ∀ u, |f u| ≤ M * (1 + u ^ 2) ^ 2) (hM : 0 ≤ M)
    (heven : ∀ u, f (-u) = f u) :
    ∫ x : ℝ, (∫ y : ℝ, f (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x =
      ∫ u : ℝ, f u * stdGaussPdf u := by
  set s := Real.sqrt (1 - ρ ^ 2)
  by_cases hs0 : s = 0
  · have hρ2 : ρ ^ 2 = 1 := by
      have : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
      rw [hs0] at this; linarith
    have hρ_eq : ρ = 1 ∨ ρ = -1 := sq_eq_one_iff.mp hρ2
    simp only [hs0, zero_mul, add_zero, integral_const_mul, integral_stdGaussPdf, mul_one]
    rcases hρ_eq with rfl | rfl
    · simp
    · simp only [neg_one_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; rw [heven x]))
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
    have hker_sym : ∀ x u : ℝ,
        stdGaussPdf ((u - ρ * x) / s) * stdGaussPdf x =
          stdGaussPdf ((x - ρ * u) / s) * stdGaussPdf u := by
      intro x u; unfold stdGaussPdf
      have harg : -(((u - ρ * x) / s) ^ 2 / 2) + -(x ^ 2 / 2) =
          -(((x - ρ * u) / s) ^ 2 / 2) + -(u ^ 2 / 2) := by
        field_simp [hs_pos.ne']; ring_nf; rw [hs2]; ring
      calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((u - ρ * x) / s) ^ 2 / 2))) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
          = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
              Real.exp (-(((u - ρ * x) / s) ^ 2 / 2) + -(x ^ 2 / 2)) := by rw [Real.exp_add]; ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
              Real.exp (-(((x - ρ * u) / s) ^ 2 / 2) + -(u ^ 2 / 2)) := by rw [harg]
        _ = _ := by rw [Real.exp_add]; ring
    have hchg : ∀ (h : ℝ → ℝ) (a : ℝ),
        ∫ y : ℝ, h (ρ * a + s * y) * stdGaussPdf y =
          s⁻¹ * ∫ u : ℝ, h u * stdGaussPdf ((u - ρ * a) / s) := by
      intro h a
      have h1 : (fun y : ℝ => h (ρ * a + s * y) * stdGaussPdf y) =
          fun y : ℝ => h (s * (y + ρ * a / s)) * stdGaussPdf ((s * (y + ρ * a / s) - ρ * a) / s) := by
        ext y; congr 1
        · congr 1; field_simp [hs_pos.ne']; ring
        · congr 1; field_simp [hs_pos.ne']; ring
      rw [h1, integral_add_right_eq_self (fun z => h (s * z) * stdGaussPdf ((s * z - ρ * a) / s)) (ρ * a / s),
          Measure.integral_comp_mul_left (fun u => h u * stdGaussPdf ((u - ρ * a) / s)) s,
          smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        s⁻¹ * (f p.2 * (stdGaussPdf ((p.2 - ρ * p.1) / s) * stdGaussPdf p.1))) (volume.prod volume) := by
      have hdom2 : Integrable (fun p : ℝ × ℝ =>
          (4 * M * (1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1) *
            ((1 + ((p.2 - ρ * p.1) / s) ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf ((p.2 - ρ * p.1) / s)))) (volume.prod volume) := by
        have hint_x : Integrable (fun x : ℝ => 4 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) :=
          ((iAdd (iAdd integrable_stdGaussPdf ((integrable_pow_mul_stdGaussPdf 2).const_mul 2))
            (integrable_pow_mul_stdGaussPdf 4)).const_mul (4 * M)).congr (Filter.Eventually.of_forall (fun x => by ring))
        have hint_y : Integrable (fun y : ℝ => (1 + y ^ 2) ^ 2 * stdGaussPdf y) :=
          (iAdd (iAdd integrable_stdGaussPdf ((integrable_pow_mul_stdGaussPdf 2).const_mul 2))
            (integrable_pow_mul_stdGaussPdf 4)).congr (Filter.Eventually.of_forall (fun y => by ring))
        have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            (4 * M * (1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1) *
              ((1 + ((p.2 - ρ * p.1) / s) ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf ((p.2 - ρ * p.1) / s)))) (volume.prod volume) := by
          refine Continuous.aestronglyMeasurable ?_
          have hc1 : Continuous (fun p : ℝ × ℝ => stdGaussPdf p.1) := stdGaussPdf_continuous.comp continuous_fst
          have hc : Continuous (fun p : ℝ × ℝ => stdGaussPdf ((p.2 - ρ * p.1) / s)) :=
            stdGaussPdf_continuous.comp (by fun_prop)
          exact ((by fun_prop : Continuous (fun p : ℝ × ℝ => 4 * M * (1 + p.1 ^ 2) ^ 2)).mul hc1).mul
            ((by fun_prop : Continuous (fun p : ℝ × ℝ => (1 + ((p.2 - ρ * p.1) / s) ^ 2) ^ 2)).mul (continuous_const.mul hc))
        refine (integrable_prod_iff hmeas).mpr ⟨Filter.Eventually.of_forall (fun x => ?_), ?_⟩
        · have hcy := (hint_y.comp_mul_left' (inv_ne_zero hs_pos.ne')).comp_sub_right (ρ * x)
          rw [show (fun y : ℝ => (4 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
              ((1 + ((y - ρ * x) / s) ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s)))) =
              fun y : ℝ => (4 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
                (s⁻¹ * ((1 + (s⁻¹ * (y - ρ * x)) ^ 2) ^ 2 * stdGaussPdf (s⁻¹ * (y - ρ * x)))) by
                  ext y; rw [div_eq_inv_mul]; ring]
          exact (hcy.const_mul s⁻¹).const_mul _
        · have hiy_eq : ∀ x : ℝ, ∫ y : ℝ,
              ‖(4 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
                ((1 + ((y - ρ * x) / s) ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s)))‖ =
              (4 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) * ∫ u : ℝ, (1 + u ^ 2) ^ 2 * stdGaussPdf u := by
            intro x
            have hnn : ∀ y : ℝ, 0 ≤ (4 * M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) *
                ((1 + ((y - ρ * x) / s) ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s))) := fun y => by
              have := stdGaussPdf_pos x; have := stdGaussPdf_pos ((y - ρ * x) / s); positivity
            simp_rw [Real.norm_of_nonneg (hnn _), integral_const_mul]
            congr 1
            rw [show (fun y : ℝ => (1 + ((y - ρ * x) / s) ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf ((y - ρ * x) / s))) =
                fun y : ℝ => s⁻¹ * ((fun z => (1 + (s⁻¹ * z) ^ 2) ^ 2 * stdGaussPdf (s⁻¹ * z)) (y - ρ * x)) by
                  ext y; rw [div_eq_inv_mul]; ring,
                integral_const_mul,
                integral_sub_right_eq_self (fun z => (1 + (s⁻¹ * z) ^ 2) ^ 2 * stdGaussPdf (s⁻¹ * z)) (ρ * x),
                Measure.integral_comp_mul_left (fun u => (1 + u ^ 2) ^ 2 * stdGaussPdf u) s⁻¹,
                smul_eq_mul, inv_inv, abs_of_pos hs_pos, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
          refine (hint_x.mul_const (∫ u : ℝ, (1 + u ^ 2) ^ 2 * stdGaussPdf u)).congr ?_
          exact Filter.Eventually.of_forall (fun x => (hiy_eq x).symm)
      refine hdom2.mono' ?_ (Filter.Eventually.of_forall (fun p => ?_))
      · exact (continuous_const.mul ((hf_cont.comp continuous_snd).mul ((stdGaussPdf_continuous.comp (by fun_prop)).mul
          (stdGaussPdf_continuous.comp continuous_fst)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos),
            abs_of_pos (stdGaussPdf_pos _), abs_of_pos (stdGaussPdf_pos _)]
        set w := (p.2 - ρ * p.1) / s
        have hu2 : 1 + p.2 ^ 2 ≤ 2 * (1 + p.1 ^ 2) * (1 + w ^ 2) := by
          have heq : p.2 = ρ * p.1 + s * w := by dsimp only [w]; field_simp [hs_pos.ne']; ring
          have hsq : p.2 ^ 2 ≤ 2 * (ρ ^ 2 * p.1 ^ 2 + s ^ 2 * w ^ 2) := by
            rw [heq]; nlinarith [sq_nonneg (ρ * p.1 - s * w)]
          have hs2_le : s ^ 2 ≤ 1 := by rw [hs2]; nlinarith [sq_nonneg ρ]
          have h1 : ρ ^ 2 * p.1 ^ 2 ≤ p.1 ^ 2 := mul_le_of_le_one_left (sq_nonneg p.1) hρ
          have h2 : s ^ 2 * w ^ 2 ≤ w ^ 2 := mul_le_of_le_one_left (sq_nonneg w) hs2_le
          nlinarith [sq_nonneg p.1, sq_nonneg w, mul_nonneg (sq_nonneg p.1) (sq_nonneg w)]
        have hu4 : (1 + p.2 ^ 2) ^ 2 ≤ 4 * (1 + p.1 ^ 2) ^ 2 * (1 + w ^ 2) ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hu2 2).trans_eq (by ring)
        have hfb : |f p.2| ≤ 4 * M * (1 + p.1 ^ 2) ^ 2 * (1 + w ^ 2) ^ 2 :=
          (hf_bd p.2).trans ((mul_le_mul_of_nonneg_left hu4 hM).trans_eq (by ring))
        have hfac : 0 ≤ s⁻¹ * (stdGaussPdf w * stdGaussPdf p.1) :=
          mul_nonneg (inv_pos.mpr hs_pos).le (mul_nonneg (stdGaussPdf_pos w).le (stdGaussPdf_pos p.1).le)
        calc s⁻¹ * (|f p.2| * (stdGaussPdf w * stdGaussPdf p.1))
            = |f p.2| * (s⁻¹ * (stdGaussPdf w * stdGaussPdf p.1)) := by ring
          _ ≤ (4 * M * (1 + p.1 ^ 2) ^ 2 * (1 + w ^ 2) ^ 2) * (s⁻¹ * (stdGaussPdf w * stdGaussPdf p.1)) :=
              mul_le_mul_of_nonneg_right hfb hfac
          _ = 4 * M * (1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1 * ((1 + w ^ 2) ^ 2 * (s⁻¹ * stdGaussPdf w)) := by ring
    have hL : ∫ x : ℝ, (∫ y : ℝ, f (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
        ∫ x : ℝ, ∫ u : ℝ, s⁻¹ * (f u * (stdGaussPdf ((u - ρ * x) / s) * stdGaussPdf x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only; rw [hchg f x, mul_assoc, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun u => by ring))
    have hR : ∫ u : ℝ, (∫ v : ℝ, f u * stdGaussPdf v) * stdGaussPdf u =
        ∫ u : ℝ, ∫ x : ℝ, s⁻¹ * (f u * (stdGaussPdf ((x - ρ * u) / s) * stdGaussPdf u)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
      dsimp only; rw [hchg (fun _ => f u) u, mul_assoc, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    have hswap : ∫ x : ℝ, (∫ y : ℝ, f (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
        ∫ u : ℝ, (∫ v : ℝ, f u * stdGaussPdf v) * stdGaussPdf u := by
      rw [hL, hR, integral_integral_swap hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun u =>
        integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))))
      dsimp only; rw [hker_sym x u]
    rw [hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only; rw [integral_const_mul, integral_stdGaussPdf, mul_one]

lemma integrable_quad_mul_stdGaussPdf {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (hbd : ∀ x, |f x| ≤ M * (1 + x ^ 2) ^ 2) :
    Integrable (fun x : ℝ => f x * stdGaussPdf x) := by
  have hdom : Integrable (fun x : ℝ => M * (1 + x ^ 2) ^ 2 * stdGaussPdf x) :=
    ((iAdd (iAdd integrable_stdGaussPdf ((integrable_pow_mul_stdGaussPdf 2).const_mul 2))
      (integrable_pow_mul_stdGaussPdf 4)).const_mul M).congr
      (Filter.Eventually.of_forall (fun x => by ring))
  exact hdom.mono' (hf.mul stdGaussPdf_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
      exact mul_le_mul_of_nonneg_right (hbd x) (stdGaussPdf_pos x).le))

theorem mehler_even_finitesum_integral_le_rho4 {d₁ d₂ : ℕ}
    (w₁ : Fin (d₁ + 1) → ℝ) (w₂ : Fin (d₂ + 1) → ℝ) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    let F₁ := gaussExpPoly w₁
    let F₂ := gaussExpPoly w₂
    let f01 := ∫ x, F₁ x * stdGaussPdf x
    let f21 := ∫ x, F₁ x * hermite2 x * stdGaussPdf x
    let f02 := ∫ x, F₂ x * stdGaussPdf x
    let f22 := ∫ x, F₂ x * hermite2 x * stdGaussPdf x
    let r₁ := fun x => F₁ x - f01 - f21 * hermite2 x
    let r₂ := fun x => F₂ x - f02 - f22 * hermite2 x
    |∫ x : ℝ, (∫ y : ℝ, r₁ x * r₂ (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x| ≤
      ρ ^ 4 * Real.sqrt ((∫ x : ℝ, r₁ x ^ 2 * stdGaussPdf x) * (∫ x : ℝ, r₂ x ^ 2 * stdGaussPdf x)) := by
  intro F₁ F₂ f01 f21 f02 f22 r₁ r₂
  set a1 := gaussExpCoeff w₁
  set a2 := gaussExpCoeff w₂
  have hf01 : f01 = a1 0 := (gaussExpCoeff_zero w₁).symm
  have hf21 : f21 = a1 1 := (gaussExpCoeff_one w₁).symm
  have hf02 : f02 = a2 0 := (gaussExpCoeff_zero w₂).symm
  have hf22 : f22 = a2 1 := (gaussExpCoeff_one w₂).symm
  set s := Real.sqrt (1 - ρ ^ 2)
  set M₁ := ∑ m : Fin (d₁ + 1), |w₁ m|
  set M₂ := ∑ m : Fin (d₂ + 1), |w₂ m|
  have hM1_nn : 0 ≤ M₁ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM2_nn : 0 ≤ M₂ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hF1_ev : ∀ x, F₁ (-x) = F₁ x := fun x => by simp [F₁, gaussExpPoly]
  have hF2_ev : ∀ x, F₂ (-x) = F₂ x := fun x => by simp [F₂, gaussExpPoly]
  have hh2_ev : ∀ x, hermite2 (-x) = hermite2 x := fun x => by simp [hermite2]
  have hh2_bd : ∀ x, |hermite2 x| ≤ 1 + x ^ 2 := fun x => by
    unfold hermite2
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h1 : |x ^ 2 - 1| ≤ x ^ 2 + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x), abs_one])
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_self (abs_nonneg _) hs2).trans (by linarith)
  have hnorm_sq : ∀ {d : ℕ} (w : Fin (d + 1) → ℝ),
      (∫ x : ℝ, (gaussExpPoly w x - gaussExpCoeff w 0 - gaussExpCoeff w 1 * hermite2 x) ^ 2 * stdGaussPdf x) =
        ∑' k : ℕ, gaussExpCoeff w (k + 2) ^ 2 := by
    intro d w
    set a := gaussExpCoeff w; set F := gaussExpPoly w; set M := ∑ m : Fin (d + 1), |w m|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hsum := hasSum_gaussExpPoly_sq w
    have hsplit : (∫ x : ℝ, F x ^ 2 * stdGaussPdf x) =
        a 0 ^ 2 + a 1 ^ 2 + ∑' k : ℕ, a (k + 2) ^ 2 := by
      rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add,
          ((summable_nat_add_iff 1).mpr hsum.summable).tsum_eq_zero_add]
      dsimp only [a]
      simp only [zero_add, show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ => rfl]
      ring
    have hexp : (fun x : ℝ => (F x - a 0 - a 1 * hermite2 x) ^ 2 * stdGaussPdf x) =
        fun x : ℝ => (((F x ^ 2 * stdGaussPdf x - (2 * a 0) * (F x * stdGaussPdf x)) -
          (2 * a 1) * (F x * hermite2 x * stdGaussPdf x)) +
          (a 0 ^ 2 * stdGaussPdf x + (2 * a 0 * a 1) * (hermite2 x * stdGaussPdf x))) +
          a 1 ^ 2 * (hermite2 x ^ 2 * stdGaussPdf x) := by ext x; ring
    have hiF2 : Integrable (fun x => F x ^ 2 * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (M := M ^ 2) ((gaussExpPoly_continuous w).pow 2)
        (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (gaussExpPoly_abs_le w x) 2)
    have hiF : Integrable (fun x => F x * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (M := M) (gaussExpPoly_continuous w) (gaussExpPoly_abs_le w)
    have hiFh : Integrable (fun x => F x * hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := M) ((gaussExpPoly_continuous w).mul (by unfold hermite2; fun_prop))
        (fun x => by
          rw [abs_mul]
          exact (mul_le_mul (gaussExpPoly_abs_le w x) (hh2_bd x) (abs_nonneg _) hM_nn).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hM_nn))
    have hih : Integrable (fun x => hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := 1) (by unfold hermite2; fun_prop)
        (fun x => by have := hh2_bd x; nlinarith [sq_nonneg x])
    have hih2 : Integrable (fun x => hermite2 x ^ 2 * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := 1) (by unfold hermite2; fun_prop)
        (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hh2_bd x) 2).trans_eq (by ring))
    rw [hexp,
        integral_add (iAdd (iSub (iSub hiF2 (hiF.const_mul _)) (hiFh.const_mul _))
          (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _))) (hih2.const_mul _),
        integral_add (iSub (iSub hiF2 (hiF.const_mul _)) (hiFh.const_mul _))
          (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _)),
        integral_sub (iSub hiF2 (hiF.const_mul _)) (hiFh.const_mul _),
        integral_sub hiF2 (hiF.const_mul _),
        integral_add (integrable_stdGaussPdf.const_mul _) (hih.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_stdGaussPdf, gauss_expect_hermite2, gauss_expect_hermite2_sq,
        ← gaussExpCoeff_zero w, ← gaussExpCoeff_one w, hsplit]
    dsimp only [a]
    ring
  have hcov_eq :
      (∫ x : ℝ, (∫ y : ℝ, r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
        ∑' k : ℕ, a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2)) := by
    have hsum := hasSum_gaussExpPoly_cov w₁ w₂ hρ
    have hsplit : (∫ x : ℝ, (∫ y : ℝ, F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
        a1 0 * a2 0 + a1 1 * a2 1 * ρ ^ 2 +
          ∑' k : ℕ, a1 (k + 2) * a2 (k + 2) * ρ ^ (2 * (k + 2)) := by
      rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add,
          ((summable_nat_add_iff 1).mpr hsum.summable).tsum_eq_zero_add]
      dsimp only [a1, a2]
      simp only [zero_add, mul_zero, pow_zero, mul_one,
        show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ => rfl]
      ring
    have hcross1 : (∫ x : ℝ, (∫ y : ℝ, F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
        ρ ^ 2 * a1 1 := by
      have hin : ∀ x, ∫ y, F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y =
          F₁ x * (ρ ^ 2 * hermite2 x) := fun x => by
        rw [show (fun y => F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) =
            fun y => F₁ x * (hermite2 (ρ * x + s * y) * stdGaussPdf y) by ext y; ring,
            integral_const_mul, cond_expect_hermite2 hρ x]
      simp_rw [hin]
      rw [show (fun x => F₁ x * (ρ ^ 2 * hermite2 x) * stdGaussPdf x) =
          fun x => ρ ^ 2 * (F₁ x * hermite2 x * stdGaussPdf x) by ext x; ring,
          integral_const_mul, ← gaussExpCoeff_one w₁]
    have hcross2 : (∫ x : ℝ, (∫ y : ℝ, hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
        ρ ^ 2 * a2 1 := by
      rw [integral_2d_gauss_swap (g := fun x u => hermite2 x * F₂ u) (M := M₂) hρ
        ((by unfold hermite2; fun_prop : Continuous hermite2).comp continuous_fst |>.mul
          ((gaussExpPoly_continuous w₂).comp continuous_snd))
        (fun x u => by
          rw [abs_mul]
          have h1 := mul_le_mul (hh2_bd x) (gaussExpPoly_abs_le w₂ u) (abs_nonneg _) (by positivity)
          have h2 : (1 + x ^ 2) * M₂ ≤ (1 + x ^ 2) * M₂ * (1 + u ^ 2) :=
            le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg u])
          exact (h1.trans h2).trans_eq (by ring))
        hM2_nn (fun x u => by rw [hh2_ev, hF2_ev])]
      have hin : ∀ u, ∫ v, hermite2 (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) * F₂ u * stdGaussPdf v =
          F₂ u * (ρ ^ 2 * hermite2 u) := fun u => by
        rw [show (fun v => hermite2 (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) * F₂ u * stdGaussPdf v) =
            fun v => F₂ u * (hermite2 (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) * stdGaussPdf v) by ext v; ring,
            integral_const_mul, cond_expect_hermite2 hρ u]
      simp_rw [hin]
      rw [show (fun u => F₂ u * (ρ ^ 2 * hermite2 u) * stdGaussPdf u) =
          fun u => ρ ^ 2 * (F₂ u * hermite2 u * stdGaussPdf u) by ext u; ring,
          integral_const_mul, ← gaussExpCoeff_one w₂]
    have hm_F2 : (∫ x : ℝ, (∫ y : ℝ, F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) = a2 0 := by
      rw [integral_2d_gauss_marginal_snd hρ (gaussExpPoly_continuous w₂)
        (fun u => (gaussExpPoly_abs_le w₂ u).trans
          (le_mul_of_one_le_right hM2_nn (one_le_pow₀ (by nlinarith [sq_nonneg u])))) hM2_nn hF2_ev,
        ← gaussExpCoeff_zero w₂]
    have hm_h2 : (∫ x : ℝ, (∫ y : ℝ, hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) = 0 := by
      dsimp only [s]
      simp_rw [cond_expect_hermite2 hρ]
      rw [show (fun x => ρ ^ 2 * hermite2 x * stdGaussPdf x) =
          fun x => ρ ^ 2 * (hermite2 x * stdGaussPdf x) by ext x; ring,
          integral_const_mul, gauss_expect_hermite2, mul_zero]
    have hinner_exp : ∀ x : ℝ,
        (∫ y : ℝ, r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
          ((∫ y, F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x
            - a2 0 * (F₁ x * stdGaussPdf x)
            - a2 1 * ((∫ y, F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x))
          - a1 0 * ((∫ y, F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x
            - a2 0 * stdGaussPdf x
            - a2 1 * ((∫ y, hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x))
          - a1 1 * ((∫ y, hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x
            - a2 0 * (hermite2 x * stdGaussPdf x)
            - a2 1 * ((∫ y, hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x)) := by
      intro x
      have hi_F2 : Integrable (fun y => F₂ (ρ * x + s * y) * stdGaussPdf y) :=
        integrable_mul_stdGaussPdf_of_bounded (M := M₂)
          ((gaussExpPoly_continuous w₂).comp (by fun_prop)) (fun y => gaussExpPoly_abs_le w₂ _)
      have hi_h2 : Integrable (fun y => hermite2 (ρ * x + s * y) * stdGaussPdf y) := by
        refine integrable_quad_mul_stdGaussPdf (M := 2 * (1 + x ^ 2))
          ((by unfold hermite2; fun_prop : Continuous hermite2).comp (by fun_prop))
          (fun y => by
            have hb := hh2_bd (ρ * x + s * y)
            have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
            have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
              nlinarith [sq_nonneg (ρ * x - s * y), sq_nonneg x, sq_nonneg y, sq_nonneg ρ]
            have h1 : 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
              nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
            have h2 : 2 * (1 + x ^ 2) * (1 + y ^ 2) ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y]) (by positivity)
            linarith)
      have heq_y : (fun y : ℝ => r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) =
          fun y : ℝ =>
            ((F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y
              - a2 0 * (F₁ x * stdGaussPdf y))
              - a2 1 * (F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y))
            - a1 0 * ((F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * stdGaussPdf y)
              - a2 1 * (hermite2 (ρ * x + s * y) * stdGaussPdf y))
            - a1 1 * ((hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * (hermite2 x * stdGaussPdf y))
              - a2 1 * (hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y)) := by
        ext y; dsimp only [r₁, r₂]; rw [hf01, hf21, hf02, hf22]; ring
      have hsub_F2 : ∀ c : ℝ, Integrable (fun y => c * F₂ (ρ * x + s * y) * stdGaussPdf y) :=
        fun c => (hi_F2.const_mul c).congr (Filter.Eventually.of_forall (fun y => by ring))
      have hsub_h2 : ∀ c : ℝ, Integrable (fun y => c * hermite2 (ρ * x + s * y) * stdGaussPdf y) :=
        fun c => (hi_h2.const_mul c).congr (Filter.Eventually.of_forall (fun y => by ring))
      have hpartA : ∫ y : ℝ, ((F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * (F₁ x * stdGaussPdf y))
          - a2 1 * (F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y)) =
          (∫ y, F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y) - a2 0 * F₁ x
            - a2 1 * (∫ y, F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) := by
        rw [integral_sub (iSub (hsub_F2 (F₁ x)) ((integrable_stdGaussPdf.const_mul (F₁ x)).const_mul (a2 0)))
              ((hsub_h2 (F₁ x)).const_mul (a2 1)),
            integral_sub (hsub_F2 (F₁ x)) ((integrable_stdGaussPdf.const_mul (F₁ x)).const_mul (a2 0)),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_stdGaussPdf, mul_one]
      have hpartB : ∫ y : ℝ, ((F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * stdGaussPdf y)
          - a2 1 * (hermite2 (ρ * x + s * y) * stdGaussPdf y)) =
          (∫ y, F₂ (ρ * x + s * y) * stdGaussPdf y) - a2 0
            - a2 1 * (∫ y, hermite2 (ρ * x + s * y) * stdGaussPdf y) := by
        rw [integral_sub (iSub hi_F2 (integrable_stdGaussPdf.const_mul (a2 0))) (hi_h2.const_mul (a2 1)),
            integral_sub hi_F2 (integrable_stdGaussPdf.const_mul (a2 0)),
            integral_const_mul, integral_const_mul, integral_stdGaussPdf, mul_one]
      have hpartC : ∫ y : ℝ, ((hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * (hermite2 x * stdGaussPdf y))
          - a2 1 * (hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y)) =
          (∫ y, hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y) - a2 0 * hermite2 x
            - a2 1 * (∫ y, hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y) := by
        rw [integral_sub (iSub (hsub_F2 (hermite2 x)) ((integrable_stdGaussPdf.const_mul (hermite2 x)).const_mul (a2 0)))
              ((hsub_h2 (hermite2 x)).const_mul (a2 1)),
            integral_sub (hsub_F2 (hermite2 x)) ((integrable_stdGaussPdf.const_mul (hermite2 x)).const_mul (a2 0)),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_stdGaussPdf, mul_one]
      have hiA : Integrable (fun y => (F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * (F₁ x * stdGaussPdf y))
          - a2 1 * (F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y)) :=
        iSub (iSub (hsub_F2 (F₁ x)) ((integrable_stdGaussPdf.const_mul (F₁ x)).const_mul (a2 0))) ((hsub_h2 (F₁ x)).const_mul (a2 1))
      have hiB : Integrable (fun y => (F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * stdGaussPdf y)
          - a2 1 * (hermite2 (ρ * x + s * y) * stdGaussPdf y)) :=
        iSub (iSub hi_F2 (integrable_stdGaussPdf.const_mul (a2 0))) (hi_h2.const_mul (a2 1))
      have hiC : Integrable (fun y => (hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y - a2 0 * (hermite2 x * stdGaussPdf y))
          - a2 1 * (hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y)) :=
        iSub (iSub (hsub_F2 (hermite2 x)) ((integrable_stdGaussPdf.const_mul (hermite2 x)).const_mul (a2 0))) ((hsub_h2 (hermite2 x)).const_mul (a2 1))
      rw [heq_y, integral_sub (iSub hiA (hiB.const_mul (a1 0))) (hiC.const_mul (a1 1)),
          integral_sub hiA (hiB.const_mul (a1 0)), integral_const_mul, integral_const_mul,
          hpartA, hpartB, hpartC]
      ring
    have hint_F1F2 : Integrable (fun x => (∫ y, F₁ x * F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (M := M₁ * M₂)
        (continuous_of_dominated (bound := fun y => (M₁ * M₂) * stdGaussPdf y)
          (fun x => ((continuous_const.mul ((gaussExpPoly_continuous w₂).comp (by fun_prop))).mul stdGaussPdf_continuous).aestronglyMeasurable)
          (fun x => Filter.Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (gaussExpPoly_abs_le w₁ x) (gaussExpPoly_abs_le w₂ _) (abs_nonneg _) hM1_nn) (stdGaussPdf_pos y).le)
          (integrable_stdGaussPdf.const_mul (M₁ * M₂))
          (Filter.Eventually.of_forall fun y => ((gaussExpPoly_continuous w₁).mul ((gaussExpPoly_continuous w₂).comp (by fun_prop))).mul continuous_const))
        (fun x => (abs_integral_le_integral_abs).trans <|
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_stdGaussPdf.const_mul (M₁ * M₂))
            (Filter.Eventually.of_forall fun y => by
              dsimp only
              rw [abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (gaussExpPoly_abs_le w₁ x) (gaussExpPoly_abs_le w₂ _) (abs_nonneg _) hM1_nn) (stdGaussPdf_pos y).le)).trans
            (by rw [integral_const_mul, integral_stdGaussPdf, mul_one]))
    have hint_F1 : Integrable (fun x => F₁ x * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (M := M₁) (gaussExpPoly_continuous w₁) (gaussExpPoly_abs_le w₁)
    have hint_h2 : Integrable (fun x => hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := 1) (by unfold hermite2; fun_prop) (fun x => by have := hh2_bd x; nlinarith [sq_nonneg x])
    have hint_F1h2_2d : Integrable (fun x => (∫ y, F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) := by
      have heq : (fun x => (∫ y, F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
          fun x => ρ ^ 2 * (F₁ x * hermite2 x * stdGaussPdf x) := by
        ext x
        rw [show (fun y => F₁ x * hermite2 (ρ * x + s * y) * stdGaussPdf y) =
            fun y => F₁ x * (hermite2 (ρ * x + s * y) * stdGaussPdf y) by ext y; ring,
            integral_const_mul, cond_expect_hermite2 hρ x]; ring
      rw [heq]
      exact (integrable_quad_mul_stdGaussPdf (f := fun x => F₁ x * hermite2 x) (M := M₁)
        ((gaussExpPoly_continuous w₁).mul (by unfold hermite2; fun_prop))
        (fun x => by
          rw [abs_mul]
          exact (mul_le_mul (gaussExpPoly_abs_le w₁ x) (hh2_bd x) (abs_nonneg _) hM1_nn).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hM1_nn))).const_mul (ρ ^ 2)
    have hint_F2_2d : Integrable (fun x => (∫ y, F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (M := M₂)
        (continuous_of_dominated (bound := fun y => M₂ * stdGaussPdf y)
          (fun x => (((gaussExpPoly_continuous w₂).comp (by fun_prop)).mul stdGaussPdf_continuous).aestronglyMeasurable)
          (fun x => Filter.Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
            exact mul_le_mul_of_nonneg_right (gaussExpPoly_abs_le w₂ _) (stdGaussPdf_pos y).le)
          (integrable_stdGaussPdf.const_mul M₂)
          (Filter.Eventually.of_forall fun y => ((gaussExpPoly_continuous w₂).comp (by fun_prop)).mul continuous_const))
        (fun x => (abs_integral_le_integral_abs).trans <|
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_stdGaussPdf.const_mul M₂)
            (Filter.Eventually.of_forall fun y => by
              dsimp only
              rw [abs_mul, abs_of_pos (stdGaussPdf_pos y)]
              exact mul_le_mul_of_nonneg_right (gaussExpPoly_abs_le w₂ _) (stdGaussPdf_pos y).le)).trans
            (by rw [integral_const_mul, integral_stdGaussPdf, mul_one]))
    have hint_h2_2d : Integrable (fun x => (∫ y, hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) := by
      dsimp only [s]
      simp_rw [cond_expect_hermite2 hρ]
      exact (hint_h2.const_mul (ρ ^ 2)).congr (Filter.Eventually.of_forall fun x => by ring)
    have hint_h2F2_2d : Integrable (fun x => (∫ y, hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) := by
      refine integrable_quad_mul_stdGaussPdf (f := fun x => hermite2 x * ∫ y, F₂ (ρ * x + s * y) * stdGaussPdf y) (M := M₂)
        ((by unfold hermite2; fun_prop : Continuous hermite2).mul
          (continuous_of_dominated (bound := fun y => M₂ * stdGaussPdf y)
            (fun x => (((gaussExpPoly_continuous w₂).comp (by fun_prop)).mul stdGaussPdf_continuous).aestronglyMeasurable)
            (fun x => Filter.Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
              exact mul_le_mul_of_nonneg_right (gaussExpPoly_abs_le w₂ _) (stdGaussPdf_pos y).le)
            (integrable_stdGaussPdf.const_mul M₂)
            (Filter.Eventually.of_forall fun y => ((gaussExpPoly_continuous w₂).comp (by fun_prop)).mul continuous_const)))
        (fun x => ?_) |>.congr (Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [show (fun y => hermite2 x * F₂ (ρ * x + s * y) * stdGaussPdf y) =
              fun y => hermite2 x * (F₂ (ρ * x + s * y) * stdGaussPdf y) by ext y; ring,
              integral_const_mul])
      rw [abs_mul]
      have h1 : |∫ y, F₂ (ρ * x + s * y) * stdGaussPdf y| ≤ M₂ :=
        (abs_integral_le_integral_abs).trans <|
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_stdGaussPdf.const_mul M₂)
            (Filter.Eventually.of_forall fun y => by
              dsimp only
              rw [abs_mul, abs_of_pos (stdGaussPdf_pos y)]
              exact mul_le_mul_of_nonneg_right (gaussExpPoly_abs_le w₂ _) (stdGaussPdf_pos y).le)).trans
            (by rw [integral_const_mul, integral_stdGaussPdf, mul_one])
      have h2 := mul_le_mul (hh2_bd x) h1 (abs_nonneg _) (by positivity)
      exact h2.trans ((by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by nlinarith [sq_nonneg x]) (by norm_num : 2 ≠ 0)) hM2_nn))
    have hint_h2h2_2d : Integrable (fun x => (∫ y, hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) := by
      have heq : (fun x => (∫ y, hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
          fun x => ρ ^ 2 * (hermite2 x ^ 2 * stdGaussPdf x) := by
        ext x
        rw [show (fun y => hermite2 x * hermite2 (ρ * x + s * y) * stdGaussPdf y) =
            fun y => hermite2 x * (hermite2 (ρ * x + s * y) * stdGaussPdf y) by ext y; ring,
            integral_const_mul, cond_expect_hermite2 hρ x]; ring
      rw [heq]
      exact (integrable_quad_mul_stdGaussPdf (f := fun x => hermite2 x ^ 2) (M := 1) (by unfold hermite2; fun_prop)
        (fun x => by rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) (hh2_bd x) 2; linarith)).const_mul (ρ ^ 2)
    have hIA := iSub (iSub hint_F1F2 (hint_F1.const_mul (a2 0))) (hint_F1h2_2d.const_mul (a2 1))
    have hIB := iSub (iSub hint_F2_2d (integrable_stdGaussPdf.const_mul (a2 0))) (hint_h2_2d.const_mul (a2 1))
    have hIC := iSub (iSub hint_h2F2_2d (hint_h2.const_mul (a2 0))) (hint_h2h2_2d.const_mul (a2 1))
    simp_rw [hinner_exp]
    rw [integral_sub (iSub hIA (hIB.const_mul (a1 0))) (hIC.const_mul (a1 1)),
        integral_sub hIA (hIB.const_mul (a1 0)),
        integral_const_mul, integral_const_mul,
        integral_sub (iSub hint_F1F2 (hint_F1.const_mul (a2 0))) (hint_F1h2_2d.const_mul (a2 1)),
        integral_sub hint_F1F2 (hint_F1.const_mul (a2 0)),
        integral_sub (iSub hint_F2_2d (integrable_stdGaussPdf.const_mul (a2 0))) (hint_h2_2d.const_mul (a2 1)),
        integral_sub hint_F2_2d (integrable_stdGaussPdf.const_mul (a2 0)),
        integral_sub (iSub hint_h2F2_2d (hint_h2.const_mul (a2 0))) (hint_h2h2_2d.const_mul (a2 1)),
        integral_sub hint_h2F2_2d (hint_h2.const_mul (a2 0)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hsplit, ← gaussExpCoeff_zero w₁, hcross1, hm_F2, integral_stdGaussPdf,
        hm_h2, hcross2, gauss_expect_hermite2, gauss_corr_hermite2 hρ]
    dsimp only [a1, a2]
    ring
  have hn1 : (∫ x : ℝ, r₁ x ^ 2 * stdGaussPdf x) = ∑' k : ℕ, a1 (k + 2) ^ 2 := by
    dsimp only [r₁, F₁]; rw [hf01, hf21]; exact hnorm_sq w₁
  have hn2 : (∫ x : ℝ, r₂ x ^ 2 * stdGaussPdf x) = ∑' k : ℕ, a2 (k + 2) ^ 2 := by
    dsimp only [r₂, F₂]; rw [hf02, hf22]; exact hnorm_sq w₂
  rw [hcov_eq, hn1, hn2]
  exact mehler_even_finitesum_cov_le_rho4 w₁ w₂ hρ

theorem exists_gaussExpPoly_L2_near {z : ℝ → ℝ} {M ε : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hz_cont : Continuous z) (hz_bd : ∀ x, |z x| ≤ M) (hz_ev : ∀ x, z (-x) = z x) :
    ∃ (d : ℕ) (w : Fin (d + 1) → ℝ),
      (∀ x, |gaussExpPoly w x| ≤ M + 1) ∧
      ∫ x : ℝ, (gaussExpPoly w x - z x) ^ 2 * stdGaussPdf x < ε ^ 2 := by
  have hB_pos : 0 < 2 * M + 1 := by linarith
  set R : ℝ := max 1 (2 * (2 * M + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge : 2 * (2 * M + 1) / ε ≤ R := le_max_right _ _
  set δ : ℝ := min 1 (ε / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 2 := min_le_right _ _
  set t0 : ℝ := Real.exp (-(R ^ 2 / 2))
  have ht0_pos : 0 < t0 := Real.exp_pos _
  have ht0_lt1 : t0 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hR_pos])
  let g : ℝ → ℝ := fun t => if t ≤ t0 then z R else z (Real.sqrt (-2 * Real.log t))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hL : ContinuousOn (fun _ : ℝ => z R) (Set.Icc 0 t0) := continuousOn_const
    have hR : ContinuousOn (fun t : ℝ => z (Real.sqrt (-2 * Real.log t))) (Set.Icc t0 1) :=
      hz_cont.comp_continuousOn <|
        Real.continuous_sqrt.comp_continuousOn <|
          continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le ht0_pos ht.1).ne')
    have heq_t0 : z R = z (Real.sqrt (-2 * Real.log t0)) := by
      congr 1; dsimp only [t0]; rw [Real.log_exp]; ring_nf; rw [Real.sqrt_sq hR_pos.le]
    intro t ht
    by_cases hle : t < t0
    · have hnh : Set.Icc 0 t0 ∈ nhdsWithin t (Set.Icc 0 1) :=
        mem_nhdsWithin.mpr ⟨Set.Iio t0, isOpen_Iio, hle, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩
      have hL1 : ContinuousWithinAt (fun _ : ℝ => z R) (Set.Icc 0 1) t :=
        continuousWithinAt_const
      exact hL1.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnh fun u hu => by simp [g, hu.2])
        (by simp [g, hle.le])
    · push Not at hle
      by_cases hgt : t0 < t
      · have hnh : Set.Icc t0 1 ∈ nhdsWithin t (Set.Icc 0 1) :=
          mem_nhdsWithin.mpr ⟨Set.Ioi t0, isOpen_Ioi, hgt, fun u hu => ⟨hu.1.le, hu.2.2⟩⟩
        have hR1 : ContinuousWithinAt (fun t : ℝ => z (Real.sqrt (-2 * Real.log t))) (Set.Icc 0 1) t :=
          (hR.continuousWithinAt ⟨hle, ht.2⟩).mono_of_mem_nhdsWithin hnh
        exact hR1.congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh fun u hu => by
            by_cases h' : u ≤ t0
            · have : u = t0 := le_antisymm h' hu.1
              subst this; simp [g, heq_t0]
            · simp [g, h'])
          (by simp [g, not_le.mpr hgt])
      · have hteq : t = t0 := le_antisymm (le_of_not_gt hgt) hle
        subst hteq
        rw [ContinuousWithinAt]
        refine Metric.tendsto_nhds.mpr fun η hη => ?_
        have hLc := Metric.tendsto_nhds.mp (hL.continuousWithinAt ⟨ht0_pos.le, le_rfl⟩) η hη
        have hRc := Metric.tendsto_nhds.mp (hR.continuousWithinAt ⟨le_rfl, ht0_lt1.le⟩) η hη
        have h1 := mem_nhdsWithin.mp hLc
        have h2 := mem_nhdsWithin.mp hRc
        rcases h1 with ⟨U1, hU1o, hU1m, hU1s⟩
        rcases h2 with ⟨U2, hU2o, hU2m, hU2s⟩
        refine mem_nhdsWithin.mpr ⟨U1 ∩ U2, hU1o.inter hU2o, ⟨hU1m, hU2m⟩, fun u hu => ?_⟩
        by_cases h' : u ≤ t0
        · simpa [g, h'] using hU1s ⟨hu.1.1, hu.2.1, h'⟩
        · simpa [g, h', heq_t0] using hU2s ⟨hu.1.2, (lt_of_not_ge h').le, hu.2.2⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont δ hδ_pos
  let d : ℕ := P.natDegree
  let w : Fin (d + 1) → ℝ := fun m => P.coeff m
  have hF_eq : ∀ x : ℝ, gaussExpPoly w x = P.eval (Real.exp (-(x ^ 2 / 2))) := by
    intro x
    rw [Polynomial.eval_eq_sum_range, gaussExpPoly, Fin.sum_univ_eq_sum_range (f := fun m => P.coeff m * Real.exp (-(m : ℝ) * x ^ 2 / 2))]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
  have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M := fun t _ => by
    dsimp only [g]; split_ifs <;> exact hz_bd _
  have ht_mem : ∀ x : ℝ, Real.exp (-(x ^ 2 / 2)) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩
  have hF_bd : ∀ x : ℝ, |gaussExpPoly w x| ≤ M + 1 := fun x => by
    rw [hF_eq x]
    have hp := hP _ (ht_mem x)
    have hgb := hg_bd _ (ht_mem x)
    have := abs_add_le (P.eval (Real.exp (-(x ^ 2 / 2))) - g (Real.exp (-(x ^ 2 / 2)))) (g (Real.exp (-(x ^ 2 / 2))))
    simp only [sub_add_cancel] at this; linarith
  have hF_near : ∀ x : ℝ, |x| ≤ R → |gaussExpPoly w x - z x| < δ := fun x hx => by
    rw [hF_eq x]
    have hge_t0 : t0 ≤ Real.exp (-(x ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      have : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
      linarith
    have hgz : g (Real.exp (-(x ^ 2 / 2))) = z x := by
      dsimp only [g]
      by_cases heq : Real.exp (-(x ^ 2 / 2)) ≤ t0
      · have h1 : Real.exp (-(x ^ 2 / 2)) = t0 := le_antisymm heq hge_t0
        have hsq : x ^ 2 = R ^ 2 := by have := congrArg Real.log h1; simp [t0, Real.log_exp] at this; linarith
        have habs : |x| = R := by
          have := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR_pos.le] at this
        simp only [heq, ↓reduceIte]; rw [← habs]
        rcases abs_choice x with hx' | hx'
        · rw [hx']
        · rw [hx', hz_ev]
      · simp only [heq, ↓reduceIte, Real.log_exp]
        have : -2 * -(x ^ 2 / 2) = x ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs]
        rcases abs_choice x with hx' | hx'
        · rw [hx']
        · rw [hx', hz_ev]
    rw [← hgz]; exact hP _ (ht_mem x)
  have hpt : ∀ x : ℝ, (gaussExpPoly w x - z x) ^ 2 ≤ δ ^ 2 + (2 * M + 1) ^ 2 * (x ^ 2 / R ^ 2) := fun x => by
    by_cases hx : |x| ≤ R
    · have h1 : (gaussExpPoly w x - z x) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (gaussExpPoly w x - z x)]) (hF_near x hx).le
      have h2 : 0 ≤ (2 * M + 1) ^ 2 * (x ^ 2 / R ^ 2) := by positivity
      linarith
    · push Not at hx
      have hdiff : |gaussExpPoly w x - z x| ≤ 2 * M + 1 := by
        calc |gaussExpPoly w x - z x| ≤ |gaussExpPoly w x| + |z x| := abs_sub _ _
          _ ≤ (M + 1) + M := add_le_add (hF_bd x) (hz_bd x)
          _ = 2 * M + 1 := by ring
      have hsq1 : (gaussExpPoly w x - z x) ^ 2 ≤ (2 * M + 1) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (gaussExpPoly w x - z x)]) hdiff
      have hmark : 1 ≤ x ^ 2 / R ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hR_pos), ← sq_abs x]
        exact sq_le_sq' (by linarith [hR_pos, abs_nonneg x]) hx.le
      nlinarith [sq_nonneg δ, sq_nonneg (2 * M + 1)]
  refine ⟨d, w, hF_bd, ?_⟩
  have hint_l : Integrable (fun x : ℝ => (gaussExpPoly w x - z x) ^ 2 * stdGaussPdf x) :=
    integrable_mul_stdGaussPdf_of_bounded (M := (2 * M + 1) ^ 2)
      (((gaussExpPoly_continuous w).sub hz_cont).pow 2)
      (fun x => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hF_bd x, hz_bd x])) 2)
  have hint_r : Integrable (fun x : ℝ => (δ ^ 2 + (2 * M + 1) ^ 2 * (x ^ 2 / R ^ 2)) * stdGaussPdf x) :=
    (iAdd (integrable_stdGaussPdf.const_mul (δ ^ 2))
      ((integrable_pow_mul_stdGaussPdf 2).const_mul ((2 * M + 1) ^ 2 / R ^ 2))).congr
      (Filter.Eventually.of_forall fun x => by ring)
  have hle_int := integral_mono hint_l hint_r (fun x => mul_le_mul_of_nonneg_right (hpt x) (stdGaussPdf_pos x).le)
  have hr_val : ∫ x : ℝ, (δ ^ 2 + (2 * M + 1) ^ 2 * (x ^ 2 / R ^ 2)) * stdGaussPdf x =
      δ ^ 2 + (2 * M + 1) ^ 2 / R ^ 2 := by
    have heq : (fun x : ℝ => (δ ^ 2 + (2 * M + 1) ^ 2 * (x ^ 2 / R ^ 2)) * stdGaussPdf x) =
        fun x : ℝ => δ ^ 2 * stdGaussPdf x + ((2 * M + 1) ^ 2 / R ^ 2) * (x ^ 2 * stdGaussPdf x) := by ext x; ring
    rw [heq, integral_add (integrable_stdGaussPdf.const_mul _) ((integrable_pow_mul_stdGaussPdf 2).const_mul _),
        integral_const_mul, integral_const_mul, integral_stdGaussPdf, gauss_moment_2, mul_one, mul_one]
  rw [hr_val] at hle_int
  have hδ2 : δ ^ 2 ≤ ε ^ 2 / 4 := by nlinarith [hδ_pos, hδ_eps]
  have htail : (2 * M + 1) ^ 2 / R ^ 2 ≤ ε ^ 2 / 4 := by
    have h1 : 2 * (2 * M + 1) ≤ R * ε := (div_le_iff₀ hε).mp hR_ge
    have h2 : 4 * (2 * M + 1) ^ 2 ≤ R ^ 2 * ε ^ 2 := by nlinarith [h1, hB_pos, hR_pos, hε]
    rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by norm_num : (0 : ℝ) < 4)]; linarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  linarith

private lemma mehler_shift_sq_le {ρ x y : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have hs2 : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith only [hρ])
  nlinarith only [hρ, hs2, sq_nonneg (ρ * x - Real.sqrt (1 - ρ ^ 2) * y), sq_nonneg x, sq_nonneg y, sq_nonneg ρ]

private lemma integrable_mehler_inner {v : ℝ → ℝ} {Cv ρ x c : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hCv : 0 ≤ Cv) (hvc : Continuous v) (hvb : ∀ y, |v y| ≤ Cv * (1 + y ^ 2)) :
    Integrable (fun y => c * v (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) := by
  set s := Real.sqrt (1 - ρ ^ 2)
  refine integrable_quad_mul_stdGaussPdf (M := (|c| + 1) * (2 * Cv * (1 + x ^ 2)))
    (continuous_const.mul (hvc.comp (by fun_prop))) fun y => ?_
  rw [abs_mul]
  have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := mehler_shift_sq_le hρ
  have hbase : 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith only [hsq, sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have hvy : |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + x ^ 2) * (1 + y ^ 2) :=
    (hvb (ρ * x + s * y)).trans ((mul_le_mul_of_nonneg_left hbase hCv).trans_eq (by ring))
  have h1 := mul_le_mul (show |c| ≤ |c| + 1 by linarith only) hvy (abs_nonneg _) (by positivity)
  have hy12 : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 2 := by nlinarith only [sq_nonneg y]
  exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hy12 (by positivity))

private lemma integrable_mehler_pair {u v : ℝ → ℝ} {Cu Cv ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (huc : Continuous u) (hub : ∀ x, |u x| ≤ Cu * (1 + x ^ 2))
    (hvc : Continuous v) (hvb : ∀ x, |v x| ≤ Cv * (1 + x ^ 2)) :
    Integrable (fun x : ℝ => (∫ y : ℝ, u x * v (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x) := by
  set s := Real.sqrt (1 - ρ ^ 2)
  have hcont_in : Continuous (fun x => ∫ y : ℝ, u x * v (ρ * x + s * y) * stdGaussPdf y) := by
    refine continuous_iff_continuousAt.mpr fun x0 => MeasureTheory.continuousAt_of_dominated
      (bound := fun y => (|u x0| + 1) * (2 * Cv * (1 + (|x0| + 1) ^ 2 + y ^ 2)) * stdGaussPdf y)
      (Filter.Eventually.of_forall fun x => ((continuous_const.mul (hvc.comp (by fun_prop))).mul stdGaussPdf_continuous).aestronglyMeasurable)
      ?_ ((iAdd (integrable_stdGaussPdf.const_mul (1 + (|x0| + 1) ^ 2)) (integrable_pow_mul_stdGaussPdf 2))
          |>.const_mul ((|u x0| + 1) * (2 * Cv)) |>.congr (Filter.Eventually.of_forall fun y => by dsimp only; ring))
      (Filter.Eventually.of_forall fun y => ((huc.mul (hvc.comp (by fun_prop))).mul continuous_const).continuousAt)
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp huc.continuousAt 1 zero_lt_one
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x0 (lt_min hδu_pos zero_lt_one)) fun x hx =>
      Filter.Eventually.of_forall fun y => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hux : |u x| ≤ |u x0| + 1 := by
      have h1 := hδu (lt_of_lt_of_le hx (min_le_left _ _))
      rw [Real.dist_eq] at h1; linarith only [h1, abs_sub_abs_le_abs_sub (u x) (u x0)]
    have hax : |x| ≤ |x0| + 1 := by linarith only [abs_sub_abs_le_abs_sub x x0, lt_of_lt_of_le hx (min_le_right _ _)]
    have hx2 : x ^ 2 ≤ (|x0| + 1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg x, hax]) hax
    have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := mehler_shift_sq_le hρ
    have hvy_le : |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + (|x0| + 1) ^ 2 + y ^ 2) :=
      (hvb (ρ * x + s * y)).trans ((mul_le_mul_of_nonneg_left (show 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + (|x0| + 1) ^ 2 + y ^ 2) by nlinarith only [hsq, hx2, sq_nonneg y]) hCv).trans_eq (by ring))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hux hvy_le (abs_nonneg _) (by positivity)) (stdGaussPdf_pos y).le
  refine integrable_quad_mul_stdGaussPdf (M := Cu * 2 * Cv * ∫ y : ℝ, (1 + y ^ 2) * stdGaussPdf y) hcont_in fun x => ?_
  have hv_xy : ∀ y : ℝ, |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + x ^ 2) * (1 + y ^ 2) := fun y => by
    have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := mehler_shift_sq_le hρ
    have hbase : 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
      nlinarith only [hsq, sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
    exact (hvb (ρ * x + s * y)).trans ((mul_le_mul_of_nonneg_left hbase hCv).trans_eq (by ring))
  have hi1 : Integrable (fun y => (u x * v (ρ * x + s * y)) * stdGaussPdf y) :=
    integrable_mehler_inner hρ hCv hvc hvb
  have hiD : Integrable (fun y => (Cu * (1 + x ^ 2) * 2 * Cv * (1 + x ^ 2)) * ((1 + y ^ 2) * stdGaussPdf y)) :=
    ((iAdd integrable_stdGaussPdf (integrable_pow_mul_stdGaussPdf 2)).const_mul (Cu * (1 + x ^ 2) * 2 * Cv * (1 + x ^ 2))).congr (Filter.Eventually.of_forall fun y => by dsimp only; ring)
  calc |∫ y, u x * v (ρ * x + s * y) * stdGaussPdf y|
      ≤ ∫ y, |u x * v (ρ * x + s * y) * stdGaussPdf y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (Cu * (1 + x ^ 2) * 2 * Cv * (1 + x ^ 2)) * ((1 + y ^ 2) * stdGaussPdf y) :=
        integral_mono hi1.abs hiD fun y => by
          rw [abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul (hub x) (hv_xy y) (abs_nonneg _) (by positivity)) (stdGaussPdf_pos y).le
          exact h1.trans_eq (by ring)
    _ = (Cu * 2 * Cv * ∫ y : ℝ, (1 + y ^ 2) * stdGaussPdf y) * (1 + x ^ 2) ^ 2 := by rw [integral_const_mul]; ring

theorem mehler_even_continuous_bounded_cov_le_rho4 {z₁ z₂ : ℝ → ℝ} {M₁ M₂ ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hc1 : Continuous z₁) (hb1 : ∀ x, |z₁ x| ≤ M₁) (he1 : ∀ x, z₁ (-x) = z₁ x)
    (hc2 : Continuous z₂) (hb2 : ∀ x, |z₂ x| ≤ M₂) (he2 : ∀ x, z₂ (-x) = z₂ x) :
    let f01 := ∫ x, z₁ x * stdGaussPdf x
    let f21 := ∫ x, z₁ x * hermite2 x * stdGaussPdf x
    let f02 := ∫ x, z₂ x * stdGaussPdf x
    let f22 := ∫ x, z₂ x * hermite2 x * stdGaussPdf x
    let r₁ := fun x => z₁ x - f01 - f21 * hermite2 x
    let r₂ := fun x => z₂ x - f02 - f22 * hermite2 x
    |∫ x : ℝ, (∫ y : ℝ, r₁ x * r₂ (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x| ≤
      ρ ^ 4 * Real.sqrt ((∫ x : ℝ, r₁ x ^ 2 * stdGaussPdf x) * (∫ x : ℝ, r₂ x ^ 2 * stdGaussPdf x)) := by
  intro f01 f21 f02 f22 r₁ r₂
  set s := Real.sqrt (1 - ρ ^ 2)
  have hh2_bd : ∀ x, |hermite2 x| ≤ 1 + x ^ 2 := fun x => by
    unfold hermite2
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h1 : |x ^ 2 - 1| ≤ x ^ 2 + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x), abs_one])
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_self (abs_nonneg _) hs2).trans (by linarith)
  have hL2_proj : ∀ {F z : ℝ → ℝ} {CF Cz : ℝ}, 0 ≤ CF → 0 ≤ Cz →
      Continuous F → (∀ x, |F x| ≤ CF) → Continuous z → (∀ x, |z x| ≤ Cz) →
      let a0 := ∫ x, F x * stdGaussPdf x; let a2 := ∫ x, F x * hermite2 x * stdGaussPdf x
      let b0 := ∫ x, z x * stdGaussPdf x; let b2 := ∫ x, z x * hermite2 x * stdGaussPdf x
      let rF := fun x => F x - a0 - a2 * hermite2 x
      let rz := fun x => z x - b0 - b2 * hermite2 x
      (∫ x, (rF x - rz x) ^ 2 * stdGaussPdf x) ≤ ∫ x, (F x - z x) ^ 2 * stdGaussPdf x := by
    intro F z CF Cz hCF hCz hFc hFb hzc hzb a0 a2 b0 b2 rF rz
    set g := fun x => F x - z x
    set d0 := a0 - b0; set d2 := a2 - b2
    have hM : 0 ≤ CF + Cz := by linarith
    have hgb : ∀ x, |g x| ≤ CF + Cz := fun x => (abs_sub _ _).trans (add_le_add (hFb x) (hzb x))
    have hiF := integrable_mul_stdGaussPdf_of_bounded hFc hFb
    have hiz := integrable_mul_stdGaussPdf_of_bounded hzc hzb
    have hd0_eq : d0 = ∫ x, g x * stdGaussPdf x := by
      dsimp only [d0, a0, b0, g]
      rw [← integral_sub hiF hiz]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hiFh : Integrable (fun x => F x * hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := CF) (hFc.mul (by unfold hermite2; fun_prop))
        (fun x => by
          rw [abs_mul]
          exact (mul_le_mul (hFb x) (hh2_bd x) (abs_nonneg _) hCF).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hCF))
    have hizh : Integrable (fun x => z x * hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := Cz) (hzc.mul (by unfold hermite2; fun_prop))
        (fun x => by
          rw [abs_mul]
          exact (mul_le_mul (hzb x) (hh2_bd x) (abs_nonneg _) hCz).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hCz))
    have hd2_eq : d2 = ∫ x, g x * hermite2 x * stdGaussPdf x := by
      dsimp only [d2, a2, b2, g]
      rw [← integral_sub hiFh hizh]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hig2 : Integrable (fun x => g x ^ 2 * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (M := (CF + Cz) ^ 2) ((hFc.sub hzc).pow 2)
        (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2)
    have hig : Integrable (fun x => g x * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (hFc.sub hzc) hgb
    have high : Integrable (fun x => g x * hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := CF + Cz) ((hFc.sub hzc).mul (by unfold hermite2; fun_prop))
        (fun x => by
          rw [abs_mul]
          exact (mul_le_mul (hgb x) (hh2_bd x) (abs_nonneg _) hM).trans
            (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hM))
    have hih : Integrable (fun x => hermite2 x * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := 1) (by unfold hermite2; fun_prop) (fun x => by have := hh2_bd x; nlinarith [sq_nonneg x])
    have hih2 : Integrable (fun x => hermite2 x ^ 2 * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := 1) (by unfold hermite2; fun_prop)
        (fun x => by rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) (hh2_bd x) 2; linarith)
    have hexp : (fun x => (rF x - rz x) ^ 2 * stdGaussPdf x) =
        fun x => (((g x ^ 2 * stdGaussPdf x - (2 * d0) * (g x * stdGaussPdf x)) -
          (2 * d2) * (g x * hermite2 x * stdGaussPdf x)) +
          (d0 ^ 2 * stdGaussPdf x + (2 * d0 * d2) * (hermite2 x * stdGaussPdf x))) +
          d2 ^ 2 * (hermite2 x ^ 2 * stdGaussPdf x) := by ext x; dsimp only [rF, rz, g, d0, d2]; ring
    rw [hexp,
        integral_add (iAdd (iSub (iSub hig2 (hig.const_mul _)) (high.const_mul _))
          (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _))) (hih2.const_mul _),
        integral_add (iSub (iSub hig2 (hig.const_mul _)) (high.const_mul _))
          (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _)),
        integral_sub (iSub hig2 (hig.const_mul _)) (high.const_mul _),
        integral_sub hig2 (hig.const_mul _),
        integral_add (integrable_stdGaussPdf.const_mul _) (hih.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_stdGaussPdf, gauss_expect_hermite2, gauss_expect_hermite2_sq, ← hd0_eq, ← hd2_eq]
    nlinarith [sq_nonneg d0, sq_nonneg d2]
  have h2d_cs : ∀ {u v : ℝ → ℝ} {Cu Cv : ℝ}, 0 ≤ Cu → 0 ≤ Cv →
      Continuous u → (∀ x, |u x| ≤ Cu * (1 + x ^ 2)) →
      Continuous v → (∀ x, |v x| ≤ Cv * (1 + x ^ 2)) → (∀ x, v (-x) = v x) →
      |∫ x : ℝ, (∫ y : ℝ, u x * v (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x| ≤
        Real.sqrt (∫ x : ℝ, u x ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x : ℝ, v x ^ 2 * stdGaussPdf x) := by
    intro u v Cu Cv hCu hCv huc hub hvc hvb hve
    have hv_xy : ∀ x y : ℝ, |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + x ^ 2) * (1 + y ^ 2) := fun x y => by
      have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
        have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
        nlinarith [sq_nonneg (ρ * x - s * y), sq_nonneg x, sq_nonneg y, sq_nonneg ρ]
      have hbase : 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
        nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
      exact (hvb (ρ * x + s * y)).trans ((mul_le_mul_of_nonneg_left hbase hCv).trans_eq (by ring))
    have hv2_xy : ∀ x y : ℝ, v (ρ * x + s * y) ^ 2 ≤ 4 * Cv ^ 2 * (1 + x ^ 2) ^ 2 * (1 + y ^ 2) ^ 2 := fun x y => by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hv_xy x y) 2).trans_eq (by ring)
    have hinner_cs : ∀ x : ℝ,
        |∫ y : ℝ, u x * v (ρ * x + s * y) * stdGaussPdf y| ≤
          |u x| * Real.sqrt (∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) := fun x => by
      have hi1 : Integrable (fun y => (1 : ℝ) ^ 2 * stdGaussPdf y) := by simpa using integrable_stdGaussPdf
      have hiV2 : Integrable (fun y => v (ρ * x + s * y) ^ 2 * stdGaussPdf y) :=
        integrable_quad_mul_stdGaussPdf (M := 4 * Cv ^ 2 * (1 + x ^ 2) ^ 2)
          ((hvc.comp (by fun_prop)).pow 2)
          (fun y => by rw [abs_of_nonneg (sq_nonneg _)]; exact hv2_xy x y)
      have hiV : Integrable (fun y => 1 * v (ρ * x + s * y) * stdGaussPdf y) :=
        integrable_quad_mul_stdGaussPdf (M := 2 * Cv * (1 + x ^ 2))
          (continuous_const.mul (hvc.comp (by fun_prop)))
          (fun y => by
            rw [one_mul]
            exact (hv_xy x y).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y]) (by positivity)))
      have hcs := gauss_cauchy_schwarz hi1 hiV2 hiV
      simp only [one_pow, one_mul, integral_stdGaussPdf] at hcs
      have hrew : ∫ y : ℝ, u x * v (ρ * x + s * y) * stdGaussPdf y =
          u x * ∫ y : ℝ, v (ρ * x + s * y) * stdGaussPdf y := by
        rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rw [hrew, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
    have hV2_cont : Continuous (fun x => ∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) := by
      refine continuous_iff_continuousAt.mpr fun x0 => ?_
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun y => (2 * Cv * (1 + (|x0| + 1) ^ 2 + y ^ 2)) ^ 2 * stdGaussPdf y)
        (Filter.Eventually.of_forall fun x => (((hvc.comp (by fun_prop)).pow 2).mul stdGaussPdf_continuous).aestronglyMeasurable)
        ?_ ?_ (Filter.Eventually.of_forall fun y => ((hvc.comp (by fun_prop)).pow 2).mul continuous_const |>.continuousAt)
      · refine Filter.eventually_of_mem (Metric.ball_mem_nhds x0 zero_lt_one) fun x hx =>
          Filter.Eventually.of_forall fun y => ?_
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hax : |x| ≤ |x0| + 1 := by linarith [abs_sub_abs_le_abs_sub x x0]
        have hx2 : x ^ 2 ≤ (|x0| + 1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hax
        have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := mehler_shift_sq_le hρ
        have hvb_le : |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + (|x0| + 1) ^ 2 + y ^ 2) :=
          (hvb (ρ * x + s * y)).trans ((mul_le_mul_of_nonneg_left (show 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + (|x0| + 1) ^ 2 + y ^ 2) by nlinarith [hx2, sq_nonneg y]) hCv).trans_eq (by ring))
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (stdGaussPdf_pos y).le)]
        refine mul_le_mul_of_nonneg_right ?_ (stdGaussPdf_pos y).le
        rw [← sq_abs (v _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hvb_le 2
      · refine integrable_quad_mul_stdGaussPdf (M := (2 * Cv * (1 + (|x0| + 1) ^ 2)) ^ 2)
          (by fun_prop) (fun y => ?_)
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : 1 + (|x0| + 1) ^ 2 + y ^ 2 ≤ (1 + (|x0| + 1) ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg y, sq_nonneg (|x0| + 1)]
        have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Cv)) 2
        exact h2.trans_eq (by ring)
    have hV2_int : Integrable (fun x => ∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y * stdGaussPdf x) := by
      have hV2_bd : ∀ x, |∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y| ≤
          (4 * Cv ^ 2 * ∫ y : ℝ, (1 + y ^ 2) ^ 2 * stdGaussPdf y) * (1 + x ^ 2) ^ 2 := fun x => by
        rw [abs_of_nonneg (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos y).le)]
        have hiV2 : Integrable (fun y => v (ρ * x + s * y) ^ 2 * stdGaussPdf y) :=
          integrable_quad_mul_stdGaussPdf (M := 4 * Cv ^ 2 * (1 + x ^ 2) ^ 2)
            ((hvc.comp (by fun_prop)).pow 2) (fun y => by rw [abs_of_nonneg (sq_nonneg _)]; exact hv2_xy x y)
        have hiDom : Integrable (fun y => (4 * Cv ^ 2 * (1 + x ^ 2) ^ 2) * ((1 + y ^ 2) ^ 2 * stdGaussPdf y)) :=
          ((iAdd (iAdd integrable_stdGaussPdf ((integrable_pow_mul_stdGaussPdf 2).const_mul 2))
            (integrable_pow_mul_stdGaussPdf 4)).const_mul (4 * Cv ^ 2 * (1 + x ^ 2) ^ 2)).congr (Filter.Eventually.of_forall fun y => by dsimp only; ring)
        have hle := integral_mono hiV2 hiDom (fun y => by
          have h1 := mul_le_mul_of_nonneg_right (hv2_xy x y) (stdGaussPdf_pos y).le
          exact h1.trans_eq (by ring))
        rw [integral_const_mul] at hle
        exact hle.trans_eq (by ring)
      exact (integrable_quad_mul_stdGaussPdf
        (M := 4 * Cv ^ 2 * ∫ y : ℝ, (1 + y ^ 2) ^ 2 * stdGaussPdf y) hV2_cont hV2_bd).congr
        (Filter.Eventually.of_forall fun x => (integral_mul_const _ _).symm)
    have hV2_x : Integrable (fun x => (∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x) :=
      hV2_int.congr (Filter.Eventually.of_forall fun x => integral_mul_const _ _)
    have hU2_x : Integrable (fun x => u x ^ 2 * stdGaussPdf x) :=
      integrable_quad_mul_stdGaussPdf (M := Cu ^ 2) (huc.pow 2)
        (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hub x) 2).trans_eq (by ring))
    have hUV_x : Integrable (fun x => |u x| * Real.sqrt (∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x) := by
      refine ((iAdd hU2_x hV2_x).const_mul (1 / 2)).mono'
        (((huc.abs).mul (Real.continuous_sqrt.comp hV2_cont)).mul stdGaussPdf_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ ∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y :=
        integral_nonneg fun y => mul_nonneg (sq_nonneg (v (ρ * x + s * y))) (stdGaussPdf_pos y).le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (stdGaussPdf_pos x).le)]
      have ham : |u x| * Real.sqrt (∫ y, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) ≤
          (1 / 2) * (u x ^ 2 + ∫ y, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) := by
        have := sq_nonneg (|u x| - Real.sqrt (∫ y, v (ρ * x + s * y) ^ 2 * stdGaussPdf y))
        rw [sub_sq, sq_abs, Real.sq_sqrt hnn] at this; linarith
      nlinarith [stdGaussPdf_pos x]
    have hcs_x := gauss_cauchy_schwarz (f := fun x => |u x|)
      (g := fun x => Real.sqrt (∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y))
      (by simpa [sq_abs] using hU2_x)
      (hV2_x.congr (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [Real.sq_sqrt (integral_nonneg (μ := volume) fun y => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos y).le)]))
      hUV_x
    have hV2_sq : ∀ x : ℝ, Real.sqrt (∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) ^ 2 =
        ∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y := fun x =>
      Real.sq_sqrt (integral_nonneg (μ := volume) fun y => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos y).le)
    simp_rw [sq_abs, hV2_sq] at hcs_x
    have hmarg : (∫ x : ℝ, (∫ y : ℝ, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x) =
        ∫ y : ℝ, v y ^ 2 * stdGaussPdf y :=
      integral_2d_gauss_marginal_snd (f := fun y => v y ^ 2) (M := Cv ^ 2) hρ (hvc.pow 2)
        (fun y => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hvb y) 2).trans_eq (by ring))
        (by positivity) (fun y => by rw [hve])
    rw [hmarg] at hcs_x
    have hlin_int : Integrable (fun x => (∫ y : ℝ, u x * v (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) := by
      have hcont_in : Continuous (fun x => ∫ y : ℝ, u x * v (ρ * x + s * y) * stdGaussPdf y) := by
        refine continuous_iff_continuousAt.mpr fun x0 => ?_
        refine MeasureTheory.continuousAt_of_dominated
          (bound := fun y => (|u x0| + 1) * (2 * Cv * (1 + (|x0| + 1) ^ 2 + y ^ 2)) * stdGaussPdf y)
          (Filter.Eventually.of_forall fun x => ((continuous_const.mul (hvc.comp (by fun_prop))).mul stdGaussPdf_continuous).aestronglyMeasurable)
          ?_ ?_ (Filter.Eventually.of_forall fun y => ((huc.mul (hvc.comp (by fun_prop))).mul continuous_const).continuousAt)
        · obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp huc.continuousAt 1 zero_lt_one
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds x0 (lt_min hδu_pos zero_lt_one)) fun x hx =>
            Filter.Eventually.of_forall fun y => ?_
          rw [Metric.mem_ball, Real.dist_eq] at hx
          have hux : |u x| ≤ |u x0| + 1 := by
            have := hδu (lt_of_lt_of_le hx (min_le_left _ _))
            rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub (u x) (u x0)]
          have hax : |x| ≤ |x0| + 1 := by linarith [abs_sub_abs_le_abs_sub x x0, lt_of_lt_of_le hx (min_le_right _ _)]
          have hx2 : x ^ 2 ≤ (|x0| + 1) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hax
          have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := mehler_shift_sq_le hρ
          have hvy_le : |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + (|x0| + 1) ^ 2 + y ^ 2) :=
            (hvb (ρ * x + s * y)).trans ((mul_le_mul_of_nonneg_left (show 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + (|x0| + 1) ^ 2 + y ^ 2) by nlinarith [hx2, sq_nonneg y]) hCv).trans_eq (by ring))
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
          refine mul_le_mul_of_nonneg_right ?_ (stdGaussPdf_pos y).le
          exact mul_le_mul hux hvy_le (abs_nonneg _) (by positivity)
        · exact ((iAdd (integrable_stdGaussPdf.const_mul (1 + (|x0| + 1) ^ 2)) (integrable_pow_mul_stdGaussPdf 2))
            |>.const_mul ((|u x0| + 1) * (2 * Cv))).congr (Filter.Eventually.of_forall fun y => by dsimp only; ring)
      exact hUV_x.mono' (hcont_in.mul stdGaussPdf_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
          exact mul_le_mul_of_nonneg_right (hinner_cs x) (stdGaussPdf_pos x).le)
    calc |∫ x, (∫ y, u x * v (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x|
        ≤ ∫ x, |(∫ y, u x * v (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, |u x| * Real.sqrt (∫ y, v (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x :=
          integral_mono hlin_int.abs hUV_x (fun x => by
            rw [abs_mul, abs_of_pos (stdGaussPdf_pos x)]
            exact mul_le_mul_of_nonneg_right (hinner_cs x) (stdGaussPdf_pos x).le)
      _ ≤ Real.sqrt ((∫ x, u x ^ 2 * stdGaussPdf x) * (∫ x, v x ^ 2 * stdGaussPdf x)) := by
          exact Real.le_sqrt_of_sq_le hcs_x
      _ = Real.sqrt (∫ x, u x ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x, v x ^ 2 * stdGaussPdf x) :=
          Real.sqrt_mul (integral_nonneg (μ := volume) fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le) _
  have hnorm_le_tri : ∀ {a b : ℝ → ℝ} {Ca Cb : ℝ}, 0 ≤ Ca → 0 ≤ Cb →
      Continuous a → (∀ x, |a x| ≤ Ca * (1 + x ^ 2)) →
      Continuous b → (∀ x, |b x| ≤ Cb * (1 + x ^ 2)) →
      Real.sqrt (∫ x, (a x + b x) ^ 2 * stdGaussPdf x) ≤
        Real.sqrt (∫ x, a x ^ 2 * stdGaussPdf x) + Real.sqrt (∫ x, b x ^ 2 * stdGaussPdf x) := by
    intro a b Ca Cb hCa hCb hac hab hbc hbb
    have hia2 := integrable_quad_mul_stdGaussPdf (f := fun x => a x ^ 2) (M := Ca ^ 2) (hac.pow 2)
      (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hab x) 2).trans_eq (by ring))
    have hib2 := integrable_quad_mul_stdGaussPdf (f := fun x => b x ^ 2) (M := Cb ^ 2) (hbc.pow 2)
      (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hbb x) 2).trans_eq (by ring))
    have hiab := integrable_quad_mul_stdGaussPdf (f := fun x => a x * b x) (M := Ca * Cb) (hac.mul hbc)
      (fun x => by rw [abs_mul]; exact (mul_le_mul (hab x) (hbb x) (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have hcs := gauss_cauchy_schwarz hia2 hib2 hiab
    have hexp : ∫ x, (a x + b x) ^ 2 * stdGaussPdf x =
        (∫ x, a x ^ 2 * stdGaussPdf x) + 2 * (∫ x, a x * b x * stdGaussPdf x) + (∫ x, b x ^ 2 * stdGaussPdf x) := by
      have h1 : (fun x => (a x + b x) ^ 2 * stdGaussPdf x) =
          fun x => (a x ^ 2 * stdGaussPdf x + 2 * (a x * b x * stdGaussPdf x)) + b x ^ 2 * stdGaussPdf x := by ext x; ring
      rw [h1, integral_add (iAdd hia2 (hiab.const_mul 2)) hib2, integral_add hia2 (hiab.const_mul 2), integral_const_mul]
    have hA_nn : 0 ≤ ∫ x, a x ^ 2 * stdGaussPdf x := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
    have hB_nn : 0 ≤ ∫ x, b x ^ 2 * stdGaussPdf x := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
    have hprod_le : ∫ x, a x * b x * stdGaussPdf x ≤
        Real.sqrt (∫ x, a x ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x, b x ^ 2 * stdGaussPdf x) := by
      rw [← Real.sqrt_mul hA_nn]; exact Real.le_sqrt_of_sq_le hcs
    have hsq : ∫ x, (a x + b x) ^ 2 * stdGaussPdf x ≤
        (Real.sqrt (∫ x, a x ^ 2 * stdGaussPdf x) + Real.sqrt (∫ x, b x ^ 2 * stdGaussPdf x)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hnorm_r1_nn : 0 ≤ ∫ x, r₁ x ^ 2 * stdGaussPdf x := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
  have hnorm_r2_nn : 0 ≤ ∫ x, r₂ x ^ 2 * stdGaussPdf x := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
  set N1 := Real.sqrt (∫ x, r₁ x ^ 2 * stdGaussPdf x)
  set N2 := Real.sqrt (∫ x, r₂ x ^ 2 * stdGaussPdf x)
  have hLHS_le : ∀ ε : ℝ, 0 < ε →
      |∫ x : ℝ, (∫ y : ℝ, r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x| ≤
        ρ ^ 4 * (N1 + ε) * (N2 + ε) + ε * (N2 + ε) + N1 * ε := by
    intro ε hε
    obtain ⟨d₁, w₁, hF1_bd, hF1_l2⟩ := exists_gaussExpPoly_L2_near hε hM1 hc1 hb1 he1
    obtain ⟨d₂, w₂, hF2_bd, hF2_l2⟩ := exists_gaussExpPoly_L2_near hε hM2 hc2 hb2 he2
    set F₁ := gaussExpPoly w₁; set F₂ := gaussExpPoly w₂
    set rF₁ := fun x => F₁ x - (∫ t, F₁ t * stdGaussPdf t) - (∫ t, F₁ t * hermite2 t * stdGaussPdf t) * hermite2 x
    set rF₂ := fun x => F₂ x - (∫ t, F₂ t * stdGaussPdf t) - (∫ t, F₂ t * hermite2 t * stdGaussPdf t) * hermite2 x
    have hfin : |∫ x : ℝ, (∫ y : ℝ, rF₁ x * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x| ≤
        ρ ^ 4 * (Real.sqrt (∫ x : ℝ, rF₁ x ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x : ℝ, rF₂ x ^ 2 * stdGaussPdf x)) := by
      have h := mehler_even_finitesum_integral_le_rho4 w₁ w₂ hρ
      dsimp only at h
      rw [Real.sqrt_mul (integral_nonneg (μ := volume) fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le)] at h
      exact h
    have hd1 : Real.sqrt (∫ x, (rF₁ x - r₁ x) ^ 2 * stdGaussPdf x) ≤ ε :=
      Real.sqrt_le_iff.mpr ⟨hε.le, (hL2_proj (by linarith) hM1 (gaussExpPoly_continuous w₁) hF1_bd hc1 hb1).trans hF1_l2.le⟩
    have hd2 : Real.sqrt (∫ x, (rF₂ x - r₂ x) ^ 2 * stdGaussPdf x) ≤ ε :=
      Real.sqrt_le_iff.mpr ⟨hε.le, (hL2_proj (by linarith) hM2 (gaussExpPoly_continuous w₂) hF2_bd hc2 hb2).trans hF2_l2.le⟩
    have hr_bd : ∀ {z : ℝ → ℝ} {Cz : ℝ}, 0 ≤ Cz → (∀ x, |z x| ≤ Cz) →
        let c0 := ∫ t, z t * stdGaussPdf t; let c2 := ∫ t, z t * hermite2 t * stdGaussPdf t
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |z x - c0 - c2 * hermite2 x| ≤ C * (1 + x ^ 2) := by
      intro z Cz hCz hzb c0 c2
      refine ⟨Cz + |c0| + |c2|, by positivity, fun x => ?_⟩
      have h1 := (abs_sub (z x - c0) (c2 * hermite2 x)).trans (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hh2_bd x) (abs_nonneg c2)
      have h3 := hzb x
      nlinarith [sq_nonneg x, abs_nonneg c0, abs_nonneg c2]
    obtain ⟨Cr1, hCr1, hbr1⟩ := hr_bd hM1 hb1
    obtain ⟨Cr2, hCr2, hbr2⟩ := hr_bd hM2 hb2
    obtain ⟨CF1, hCF1, hbF1⟩ := hr_bd (by linarith) hF1_bd
    obtain ⟨CF2, hCF2, hbF2⟩ := hr_bd (by linarith) hF2_bd
    have hcr1 : Continuous r₁ := (hc1.sub continuous_const).sub (continuous_const.mul (by unfold hermite2; fun_prop))
    have hcr2 : Continuous r₂ := (hc2.sub continuous_const).sub (continuous_const.mul (by unfold hermite2; fun_prop))
    have hcF1 : Continuous rF₁ := ((gaussExpPoly_continuous w₁).sub continuous_const).sub (continuous_const.mul (by unfold hermite2; fun_prop))
    have hcF2 : Continuous rF₂ := ((gaussExpPoly_continuous w₂).sub continuous_const).sub (continuous_const.mul (by unfold hermite2; fun_prop))
    have hF2_ev : ∀ x, F₂ (-x) = F₂ x := fun x => by simp [F₂, gaussExpPoly]
    have hsub_bd : ∀ {u v : ℝ → ℝ} {Cu Cv : ℝ},
        (∀ x, |u x| ≤ Cu * (1 + x ^ 2)) → (∀ x, |v x| ≤ Cv * (1 + x ^ 2)) →
        ∀ x, |u x - v x| ≤ (Cu + Cv) * (1 + x ^ 2) := fun hu hv x =>
      (abs_sub _ _).trans ((add_le_add (hu x) (hv x)).trans_eq (by ring))
    have hN1F : Real.sqrt (∫ x, rF₁ x ^ 2 * stdGaussPdf x) ≤ N1 + ε := by
      have htri := hnorm_le_tri (a := r₁) (b := fun x => rF₁ x - r₁ x) (Cb := CF1 + Cr1) hCr1 (by linarith)
        hcr1 hbr1 (hcF1.sub hcr1) (hsub_bd hbF1 hbr1)
      have hadd1 : ∀ x, r₁ x + (rF₁ x - r₁ x) = rF₁ x := fun x => by ring
      simp_rw [hadd1] at htri; linarith
    have hN2F : Real.sqrt (∫ x, rF₂ x ^ 2 * stdGaussPdf x) ≤ N2 + ε := by
      have htri := hnorm_le_tri (a := r₂) (b := fun x => rF₂ x - r₂ x) (Cb := CF2 + Cr2) hCr2 (by linarith)
        hcr2 hbr2 (hcF2.sub hcr2) (hsub_bd hbF2 hbr2)
      have hadd2 : ∀ x, r₂ x + (rF₂ x - r₂ x) = rF₂ x := fun x => by ring
      simp_rw [hadd2] at htri; linarith
    have hterm1 := h2d_cs (u := fun x => r₁ x - rF₁ x) (v := rF₂) (Cu := Cr1 + CF1) (by linarith) hCF2
      (hcr1.sub hcF1) (hsub_bd hbr1 hbF1) hcF2 hbF2 (fun x => by dsimp only [rF₂]; rw [hF2_ev x]; simp [hermite2])
    have hterm2 := h2d_cs (u := r₁) (v := fun x => r₂ x - rF₂ x) (Cv := Cr2 + CF2) hCr1 (by linarith)
      hcr1 hbr1 (hcr2.sub hcF2) (hsub_bd hbr2 hbF2)
      (fun x => by dsimp only [r₂, rF₂]; rw [he2 x, hF2_ev x]; simp [hermite2])
    have hd1_sym : ∫ x, (r₁ x - rF₁ x) ^ 2 * stdGaussPdf x = ∫ x, (rF₁ x - r₁ x) ^ 2 * stdGaussPdf x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hd2_sym : ∫ x, (r₂ x - rF₂ x) ^ 2 * stdGaussPdf x = ∫ x, (rF₂ x - r₂ x) ^ 2 * stdGaussPdf x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hd1_sym] at hterm1; rw [hd2_sym] at hterm2
    have hsplit : (∫ x : ℝ, (∫ y : ℝ, r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
        (∫ x : ℝ, (∫ y : ℝ, rF₁ x * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) +
        (∫ x : ℝ, (∫ y : ℝ, (r₁ x - rF₁ x) * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) +
        (∫ x : ℝ, (∫ y : ℝ, r₁ x * (r₂ (ρ * x + s * y) - rF₂ (ρ * x + s * y)) * stdGaussPdf y) * stdGaussPdf x) := by
      have hp_a := integrable_mehler_pair hρ hCF1 hCF2 hcF1 hbF1 hcF2 hbF2
      have hp_b := integrable_mehler_pair (u := fun x => r₁ x - rF₁ x) hρ (Cu := Cr1 + CF1) (add_nonneg hCr1 hCF1) hCF2 (hcr1.sub hcF1) (hsub_bd hbr1 hbF1) hcF2 hbF2
      have hp_c := integrable_mehler_pair (v := fun x => r₂ x - rF₂ x) hρ (Cv := Cr2 + CF2) hCr1 (add_nonneg hCr2 hCF2) hcr1 hbr1 (hcr2.sub hcF2) (hsub_bd hbr2 hbF2)
      dsimp only [s]
      rw [← integral_add hp_a hp_b, ← integral_add (iAdd hp_a hp_b) hp_c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hi_a := integrable_mehler_inner (c := rF₁ x) (x := x) hρ hCF2 hcF2 hbF2
      have hi_b := integrable_mehler_inner (c := r₁ x - rF₁ x) (x := x) hρ hCF2 hcF2 hbF2
      have hi_c := integrable_mehler_inner (v := fun y => r₂ y - rF₂ y) (c := r₁ x) (x := x) hρ (Cv := Cr2 + CF2) (add_nonneg hCr2 hCF2) (hcr2.sub hcF2) (hsub_bd hbr2 hbF2)
      rw [← add_mul, ← add_mul, ← integral_add hi_a hi_b, ← integral_add (iAdd hi_a hi_b) hi_c]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    rw [hsplit]
    have htri :
        |(∫ x : ℝ, (∫ y : ℝ, rF₁ x * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) +
         (∫ x : ℝ, (∫ y : ℝ, (r₁ x - rF₁ x) * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) +
         (∫ x : ℝ, (∫ y : ℝ, r₁ x * (r₂ (ρ * x + s * y) - rF₂ (ρ * x + s * y)) * stdGaussPdf y) * stdGaussPdf x)| ≤
        |∫ x : ℝ, (∫ y : ℝ, rF₁ x * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x| +
        |∫ x : ℝ, (∫ y : ℝ, (r₁ x - rF₁ x) * rF₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x| +
        |∫ x : ℝ, (∫ y : ℝ, r₁ x * (r₂ (ρ * x + s * y) - rF₂ (ρ * x + s * y)) * stdGaussPdf y) * stdGaussPdf x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hp1 : ρ ^ 4 * (Real.sqrt (∫ x, rF₁ x ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x, rF₂ x ^ 2 * stdGaussPdf x)) ≤
        ρ ^ 4 * (N1 + ε) * (N2 + ε) := by
      have hm := mul_le_mul hN1F hN2F (Real.sqrt_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
    have hp2 : Real.sqrt (∫ x, (rF₁ x - r₁ x) ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x, rF₂ x ^ 2 * stdGaussPdf x) ≤
        ε * (N2 + ε) := mul_le_mul hd1 hN2F (Real.sqrt_nonneg _) hε.le
    have hp3 : Real.sqrt (∫ x, r₁ x ^ 2 * stdGaussPdf x) * Real.sqrt (∫ x, (rF₂ x - r₂ x) ^ 2 * stdGaussPdf x) ≤
        N1 * ε := mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg _)
    linarith only [htri, hfin, hterm1, hterm2, hp1, hp2, hp3]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hRHS_eq : ρ ^ 4 * Real.sqrt ((∫ x, r₁ x ^ 2 * stdGaussPdf x) * (∫ x, r₂ x ^ 2 * stdGaussPdf x)) = ρ ^ 4 * N1 * N2 := by
    rw [Real.sqrt_mul hnorm_r1_nn]; ring
  rw [hRHS_eq]
  set K : ℝ := 1 + 2 * N1 + 2 * N2 + 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set ε : ℝ := min 1 (η / K)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη hK_pos)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_K : ε * K ≤ η := by have := min_le_right 1 (η / K); exact (le_div_iff₀ hK_pos).mp this
  have hstep := hLHS_le ε hε_pos
  have hρ4 : ρ ^ 4 ≤ 1 := by nlinarith only [hρ, sq_nonneg ρ]
  have hρ4_nn : 0 ≤ ρ ^ 4 := by positivity
  have hN1_nn : 0 ≤ N1 := Real.sqrt_nonneg _
  have hN2_nn : 0 ≤ N2 := Real.sqrt_nonneg _
  have hdiff : ρ ^ 4 * (N1 + ε) * (N2 + ε) + ε * (N2 + ε) + N1 * ε - ρ ^ 4 * N1 * N2 =
      ε * (ρ ^ 4 * N1 + ρ ^ 4 * N2 + ρ ^ 4 * ε + N2 + ε + N1) := by ring
  have hfac_le : ρ ^ 4 * N1 + ρ ^ 4 * N2 + ρ ^ 4 * ε + N2 + ε + N1 ≤ K := by
    dsimp only [K]
    nlinarith only [hρ4, hρ4_nn, hε_le1, hN1_nn, hN2_nn, hε_pos]
  have hprod_le : ε * (ρ ^ 4 * N1 + ρ ^ 4 * N2 + ρ ^ 4 * ε + N2 + ε + N1) ≤ ε * K :=
    mul_le_mul_of_nonneg_left hfac_le hε_pos.le
  linarith only [hstep, hdiff, hprod_le, hε_K]

end ReverseBrunnMinkowskiLB
