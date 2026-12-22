module

public import ReverseBrunnMinkowskiLB.SampfordConcavity
public import ReverseBrunnMinkowskiLB.GaussianMehler
public import ReverseBrunnMinkowskiLB.TransferCert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.BartheIntegral


open scoped BigOperators
open Real MeasureTheory Set Finset

public section

namespace ReverseBrunnMinkowskiLB

theorem chord_le_log_invMills {s₀ s₁ s : ℝ} (hs₀ : 0 ≤ s₀) (h01 : s₀ < s₁)
    (hs : s ∈ Icc s₀ s₁) :
    Real.log (invMills s₀) +
      (Real.log (invMills s₁) - Real.log (invMills s₀)) / (s₁ - s₀) * (s - s₀) ≤
      Real.log (invMills s) := by
  have hd : 0 < s₁ - s₀ := sub_pos.mpr h01
  set t := (s - s₀) / (s₁ - s₀)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.1) hd.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hd).mpr (by linarith [hs.2])
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) * s₀ + t * s₁ = s := by
    dsimp only [t]; field_simp [hd.ne']; ring
  have hc := concaveOn_log_invMills.2 hs₀ (hs₀.trans h01.le) ht1 ht0 hsum
  simp only [smul_eq_mul] at hc
  rw [hcomb] at hc
  have hlhs : (1 - t) * Real.log (invMills s₀) + t * Real.log (invMills s₁) =
      Real.log (invMills s₀) +
        (Real.log (invMills s₁) - Real.log (invMills s₀)) / (s₁ - s₀) * (s - s₀) := by
    dsimp only [t]; field_simp [hd.ne']; ring
  linarith

theorem log_invMills_le_tangent {sₘ s : ℝ} (hsₘ : 0 ≤ sₘ) (hs : 0 ≤ s) :
    Real.log (invMills s) ≤
      Real.log (invMills sₘ) + (invMills sₘ - sₘ) * (s - sₘ) := by
  let g : ℝ → ℝ := fun t => Real.log (invMills t)
  have hanti : AntitoneOn (fun t => invMills t - t) (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => invMills t * (invMills t - t) - 1)
      (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => ((hasDerivWithinAt_invMills_Ici ht).sub (hasDerivAt_id t).hasDerivWithinAt).continuousWithinAt
    · intro t ht
      have h0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact ((hasDerivWithinAt_invMills_Ici h0).sub (hasDerivAt_id t).hasDerivWithinAt).mono interior_subset
    · intro t ht
      have h0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [sampford_ineq h0]
  have hcont : ∀ p q : ℝ, 0 ≤ p → ContinuousOn g (Icc p q) := fun p q hp t ht =>
    ((hasDerivWithinAt_log_invMills_Ici (hp.trans ht.1)).continuousWithinAt).mono
      (fun z hz => hp.trans hz.1)
  have hder : ∀ p q : ℝ, 0 ≤ p → ∀ t ∈ Ioo p q, HasDerivAt g (invMills t - t) t :=
    fun p q hp t ht =>
      (hasDerivWithinAt_log_invMills_Ici (lt_of_le_of_lt hp ht.1).le).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hp ht.1))
  rcases lt_trichotomy sₘ s with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => invMills t - t) hlt
      (hcont sₘ s hsₘ) (hder sₘ s hsₘ)
    have hdg : invMills c - c ≤ invMills sₘ - sₘ := hanti hsₘ (hsₘ.trans hc.1.le) hc.1.le
    rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hdg
    linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => invMills t - t) hgt
      (hcont s sₘ hs) (hder s sₘ hs)
    have hdg : invMills sₘ - sₘ ≤ invMills c - c := hanti (hs.trans hc.1.le) hsₘ hc.2.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hgt)] at hdg
    linarith

theorem two_tier_edge_lb {sq_term f2_prod r_geom rsq : ℝ}
    (hsq : 0 ≤ sq_term) (hf2 : 0 ≤ f2_prod) (hr : 0 ≤ r_geom)
    (hrs0 : 0 ≤ rsq) (hrs1 : rsq ≤ 1) :
    let K_base := sq_term + 2 * f2_prod * (1 / 4) + 2 * r_geom * (7 / 16)
    let val := rsq * (sq_term + 2 * f2_prod * (1 - rsq) + 2 * r_geom * (1 - rsq ^ 2))
    (rsq ≤ 3 / 4 → rsq * K_base ≤ val) ∧
    (3 / 4 < rsq → 3 * (1 - rsq) * K_base ≤ val) := by
  intro K_base val
  constructor
  · intro hlt
    have h1 : (1 / 4 : ℝ) ≤ 1 - rsq := by linarith
    have h2 : (7 / 16 : ℝ) ≤ 1 - rsq ^ 2 := by nlinarith
    have hinner : K_base ≤ sq_term + 2 * f2_prod * (1 - rsq) + 2 * r_geom * (1 - rsq ^ 2) := by
      dsimp only [K_base]; nlinarith
    exact mul_le_mul_of_nonneg_left hinner hrs0
  · intro hgt
    have hfac : 0 ≤ 1 - rsq := sub_nonneg.mpr hrs1
    have h1 : 4 * (1 - rsq) ≤ 1 := by linarith
    have h2 : (7 / 4 : ℝ) * (1 - rsq) ≤ 1 - rsq ^ 2 := by nlinarith
    have hinner : 4 * (1 - rsq) * K_base ≤
        sq_term + 2 * f2_prod * (1 - rsq) + 2 * r_geom * (1 - rsq ^ 2) := by
      dsimp only [K_base]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner hrs0
    have h3 : 3 * (1 - rsq) * K_base ≤ rsq * (4 * (1 - rsq) * K_base) := by
      have hK_nn : 0 ≤ K_base := by dsimp only [K_base]; linarith
      nlinarith
    exact h3.trans hmul

theorem two_tier_node_q_lb {n : ℕ} (c rsq : Fin n → ℝ) (N : Finset (Fin n))
    {k_out k_in : ℝ} (hko : 0 ≤ k_out) (hki : 0 ≤ k_in)
    (hc : ∀ j, 0 ≤ c j) (hrs0 : ∀ j, 0 ≤ rsq j) (hrs1 : ∀ j, rsq j ≤ 1)
    (hsum1 : ∑ j : Fin n, c j * rsq j = 1) :
    let S := ∑ j ∈ N, c j
    let q := (∑ j ∈ Nᶜ, k_out * (c j * rsq j)) + (∑ j ∈ N, k_in * (c j * (1 - rsq j)))
    k_out * (1 - S) ≤ q ∧ k_in * (S - 1) ≤ q := by
  intro S q
  have hsplit : (∑ j ∈ N, c j * rsq j) + (∑ j ∈ Nᶜ, c j * rsq j) = 1 := by
    rw [Finset.sum_add_sum_compl]; exact hsum1
  have hW_le_S : ∑ j ∈ N, c j * rsq j ≤ S :=
    Finset.sum_le_sum (fun j _ => by nlinarith [hc j, hrs1 j])
  have hW_le_1 : ∑ j ∈ N, c j * rsq j ≤ 1 := by
    have hnn : 0 ≤ ∑ j ∈ Nᶜ, c j * rsq j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hrs0 j))
    linarith
  have hq1_nn : 0 ≤ ∑ j ∈ Nᶜ, k_out * (c j * rsq j) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg hko (mul_nonneg (hc j) (hrs0 j)))
  have hq2_nn : 0 ≤ ∑ j ∈ N, k_in * (c j * (1 - rsq j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg hki (mul_nonneg (hc j) (sub_nonneg.mpr (hrs1 j))))
  constructor
  · have : k_out * (1 - S) ≤ ∑ j ∈ Nᶜ, k_out * (c j * rsq j) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith) hko
    linarith
  · have hsum_diff : ∑ j ∈ N, c j * (1 - rsq j) = S - ∑ j ∈ N, c j * rsq j := by
      have : ∀ j, c j * (1 - rsq j) = c j - c j * rsq j := fun j => by ring
      simp_rw [this, Finset.sum_sub_distrib]; rfl
    have : k_in * (S - 1) ≤ ∑ j ∈ N, k_in * (c j * (1 - rsq j)) := by
      rw [← Finset.mul_sum, hsum_diff]
      exact mul_le_mul_of_nonneg_left (by linarith) hki
    linarith

theorem gauss_interval_moment_1 (a b : ℝ) :
    ∫ t in a..b, t * stdGaussPdf t = stdGaussPdf a - stdGaussPdf b := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun x => -stdGaussPdf x) (t * stdGaussPdf t) t := by
    intro t _; refine (hasDerivAt_stdGaussPdf t).neg.congr_deriv ?_; ring
  have hint : IntervalIntegrable (fun t : ℝ => t * stdGaussPdf t) volume a b :=
    (continuous_id.mul stdGaussPdf_continuous).intervalIntegrable a b
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

theorem gauss_interval_moment_2 (a b : ℝ) :
    ∫ t in a..b, t ^ 2 * stdGaussPdf t =
      (∫ t in a..b, stdGaussPdf t) + a * stdGaussPdf a - b * stdGaussPdf b := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun x => -x * stdGaussPdf x) ((t ^ 2 - 1) * stdGaussPdf t) t := by
    intro t _
    have h := (hasDerivAt_id t).neg.mul (hasDerivAt_stdGaussPdf t)
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2 - 1) * stdGaussPdf t) volume a b :=
    (((continuous_pow 2).sub continuous_const).mul stdGaussPdf_continuous).intervalIntegrable a b
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * stdGaussPdf t) volume a b :=
    ((continuous_pow 2).mul stdGaussPdf_continuous).intervalIntegrable a b
  have hint0 : IntervalIntegrable stdGaussPdf volume a b :=
    stdGaussPdf_continuous.intervalIntegrable a b
  have hsplit : ∫ t in a..b, (t ^ 2 - 1) * stdGaussPdf t =
      (∫ t in a..b, t ^ 2 * stdGaussPdf t) - (∫ t in a..b, stdGaussPdf t) := by
    have : (fun t : ℝ => (t ^ 2 - 1) * stdGaussPdf t) =
        fun t : ℝ => t ^ 2 * stdGaussPdf t - stdGaussPdf t := by ext t; ring
    rw [this, intervalIntegral.integral_sub hint2 hint0]
  linarith

theorem gauss_interval_moment_3 (a b : ℝ) :
    ∫ t in a..b, t ^ 3 * stdGaussPdf t =
      (2 + a ^ 2) * stdGaussPdf a - (2 + b ^ 2) * stdGaussPdf b := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x => -(2 + x ^ 2) * stdGaussPdf x) (t ^ 3 * stdGaussPdf t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(2 + x ^ 2)) (-(2 * t)) t := by
      have := ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_pow 2 t)).neg
      refine this.congr_deriv ?_; ring
    refine (h1.mul (hasDerivAt_stdGaussPdf t)).congr_deriv ?_; ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 3 * stdGaussPdf t) volume a b :=
    ((continuous_pow 3).mul stdGaussPdf_continuous).intervalIntegrable a b
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

end ReverseBrunnMinkowskiLB
