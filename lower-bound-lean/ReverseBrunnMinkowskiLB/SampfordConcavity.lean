module

public import ReverseBrunnMinkowskiLB.BallBarthe
public import ReverseBrunnMinkowskiLB.GaussianMehler
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.ComponentSoundness


open scoped BigOperators
open Real MeasureTheory Set

public section

namespace ReverseBrunnMinkowskiLB

lemma hasDerivAt_stdGaussPdf (s : ℝ) :
    HasDerivAt stdGaussPdf (-s * stdGaussPdf s) s := by
  unfold stdGaussPdf
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-s) s := by
    have := ((hasDerivAt_pow 2 s).div_const 2).neg
    refine this.congr_deriv ?_; ring
  have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr_deriv ?_; ring

theorem hasDerivWithinAt_invMills_Ici {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt invMills (invMills s * (invMills s - s)) (Ici 0) s := by
  have hT_pos : 0 < stdNormTail s := stdNormTail_pos s
  have hdiv : HasDerivWithinAt (fun t : ℝ => stdGaussPdf t / stdNormTail t)
      ((-s * stdGaussPdf s * stdNormTail s - stdGaussPdf s * (-stdGaussPdf s)) / stdNormTail s ^ 2)
      (Ici 0) s :=
    ((hasDerivAt_stdGaussPdf s).div (hasDerivAt_stdNormTail s) hT_pos.ne').hasDerivWithinAt
  have heq : ∀ t ∈ Ici (0 : ℝ), invMills t = stdGaussPdf t / stdNormTail t := by
    intro t ht; unfold invMills; rw [abs_of_nonneg ht]
  have hval : (-s * stdGaussPdf s * stdNormTail s - stdGaussPdf s * (-stdGaussPdf s)) /
        stdNormTail s ^ 2 = invMills s * (invMills s - s) := by
    unfold invMills; rw [abs_of_nonneg hs]
    field_simp [hT_pos.ne']; ring
  rw [hval] at hdiv
  exact hdiv.congr heq (heq s hs)

lemma tendsto_stdGaussPdf_atTop :
    Filter.Tendsto stdGaussPdf Filter.atTop (nhds 0) := by
  unfold stdGaussPdf
  have hbot : Filter.Tendsto (fun x : ℝ => -(x ^ 2 / 2)) Filter.atTop Filter.atBot := by
    have hx : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    exact Filter.tendsto_neg_atTop_atBot.comp (hx.atTop_div_const (by norm_num))
  simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (Real.sqrt (2 * Real.pi))⁻¹

lemma tendsto_mul_stdGaussPdf_atTop :
    Filter.Tendsto (fun x : ℝ => x * stdGaussPdf x) Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ x : ℝ in Filter.atTop,
      |x * stdGaussPdf x| ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hpos : 0 ≤ x * stdGaussPdf x := mul_nonneg hx0 (stdGaussPdf_pos x).le
    rw [abs_of_nonneg hpos]
    unfold stdGaussPdf
    have h1 : x * Real.exp (-(x ^ 2 / 2)) ≤ 2 * Real.exp (-(x / 2)) := by
      have hexp_ge : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
      have hsq : x ≤ x ^ 2 / 2 := by nlinarith
      have hle1 : Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc x * Real.exp (-(x ^ 2 / 2))
          ≤ x * Real.exp (-x) := mul_le_mul_of_nonneg_left hle1 hx0
        _ = (x * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by rw [hsplit]; ring
        _ ≤ (2 * Real.exp (x / 2) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
            gcongr; linarith
        _ = 2 * Real.exp (-(x / 2)) := by
            rw [mul_assoc 2, ← Real.exp_add]; norm_num
    have hsqrt_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    calc x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.exp (-(x / 2))) :=
          mul_le_mul_of_nonneg_left h1 hsqrt_nn
      _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x / 2)) := by ring
  have hzero : Filter.Tendsto (fun x : ℝ => 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x / 2)))
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun x : ℝ => -(x / 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (2 * (Real.sqrt (2 * Real.pi))⁻¹)
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbound) hzero

theorem tail_moment_1 (s : ℝ) :
    ∫ t in Ioi s, t * stdGaussPdf t = stdGaussPdf s := by
  have hint : IntegrableOn (fun t : ℝ => t * stdGaussPdf t) (Ioi s) :=
    ((integrable_pow_mul_stdGaussPdf 1).integrableOn).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => -stdGaussPdf x) (t * stdGaussPdf t) t := by
    intro t; refine (hasDerivAt_stdGaussPdf t).neg.congr_deriv ?_; ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hderiv t) hint (by simpa using tendsto_stdGaussPdf_atTop.neg)
  linarith

theorem tail_moment_2 (s : ℝ) :
    ∫ t in Ioi s, t ^ 2 * stdGaussPdf t = s * stdGaussPdf s + stdNormTail s := by
  have hint2 : IntegrableOn (fun t : ℝ => t ^ 2 * stdGaussPdf t) (Ioi s) :=
    (integrable_pow_mul_stdGaussPdf 2).integrableOn
  have hint0 : IntegrableOn stdGaussPdf (Ioi s) :=
    integrable_stdGaussPdf.integrableOn
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => -x * stdGaussPdf x) ((t ^ 2 - 1) * stdGaussPdf t) t := by
    intro t
    have h := (hasDerivAt_id t).neg.mul (hasDerivAt_stdGaussPdf t)
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hderiv t)
    ((hint2.sub hint0).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi)
    (by
      have := tendsto_mul_stdGaussPdf_atTop.neg
      exact this.congr (fun x => by ring))
  have hsplit : ∫ t in Ioi s, (t ^ 2 - 1) * stdGaussPdf t =
      (∫ t in Ioi s, t ^ 2 * stdGaussPdf t) - (∫ t in Ioi s, stdGaussPdf t) := by
    rw [← integral_sub hint2 hint0]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)
  have hT : ∫ t in Ioi s, stdGaussPdf t = stdNormTail s := rfl
  linarith

theorem self_lt_invMills {s : ℝ} (hs : 0 ≤ s) : s < invMills s := by
  unfold invMills; rw [abs_of_nonneg hs, lt_div_iff₀ (stdNormTail_pos s)]
  have hint_t : IntegrableOn (fun t : ℝ => t * stdGaussPdf t) (Ioi s) :=
    ((integrable_pow_mul_stdGaussPdf 1).integrableOn).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  have hint_s : IntegrableOn (fun t : ℝ => s * stdGaussPdf t) (Ioi s) :=
    (integrable_stdGaussPdf.const_mul s).integrableOn
  have hpos : 0 < ∫ t in Ioi s, (t - s) * stdGaussPdf t := by
    have hsub : Ioi s ⊆ Function.support (fun t : ℝ => (t - s) * stdGaussPdf t) ∩ Ioi s :=
      fun t ht => ⟨(mul_pos (sub_pos.mpr ht) (stdGaussPdf_pos t)).ne', ht⟩
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi s)), 0 ≤ (t - s) * stdGaussPdf t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (sub_nonneg.mpr ht.le) (stdGaussPdf_pos t).le
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnn
      ((hint_t.sub hint_s).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi)).mpr ?_
    exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
  have hsplit : ∫ t in Ioi s, (t - s) * stdGaussPdf t =
      (∫ t in Ioi s, t * stdGaussPdf t) - s * stdNormTail s := by
    have : ∫ t in Ioi s, (t - s) * stdGaussPdf t =
        (∫ t in Ioi s, t * stdGaussPdf t) - ∫ t in Ioi s, s * stdGaussPdf t := by
      rw [← integral_sub hint_t hint_s]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)
    rw [this, integral_const_mul]; rfl
  linarith [tail_moment_1 s]

theorem sampford_ineq {s : ℝ} (hs : 0 ≤ s) :
    invMills s * (invMills s - s) < 1 := by
  set m := invMills s
  have hm_eq : m * stdNormTail s = stdGaussPdf s := by
    dsimp only [m]; unfold invMills; rw [abs_of_nonneg hs]
    exact div_mul_cancel₀ _ (stdNormTail_pos s).ne'
  have hint2 : IntegrableOn (fun t : ℝ => t ^ 2 * stdGaussPdf t) (Ioi s) :=
    (integrable_pow_mul_stdGaussPdf 2).integrableOn
  have hint1 : IntegrableOn (fun t : ℝ => t * stdGaussPdf t) (Ioi s) :=
    ((integrable_pow_mul_stdGaussPdf 1).integrableOn).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  have hint0 : IntegrableOn stdGaussPdf (Ioi s) :=
    integrable_stdGaussPdf.integrableOn
  have hint_lin : IntegrableOn (fun t : ℝ => t ^ 2 * stdGaussPdf t - 2 * m * (t * stdGaussPdf t) + m ^ 2 * stdGaussPdf t) (Ioi s) :=
    (hint2.sub (hint1.const_mul (2 * m))).add (hint0.const_mul (m ^ 2))
  have hint_sq : IntegrableOn (fun t : ℝ => (t - m) ^ 2 * stdGaussPdf t) (Ioi s) :=
    hint_lin.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hpos : 0 < ∫ t in Ioi s, (t - m) ^ 2 * stdGaussPdf t := by
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi s)), 0 ≤ (t - m) ^ 2 * stdGaussPdf t :=
      Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos t).le)
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hint_sq).mpr ?_
    have hsub : Ioi (max s m) ⊆ Function.support (fun t : ℝ => (t - m) ^ 2 * stdGaussPdf t) ∩ Ioi s := by
      intro t ht
      refine ⟨(mul_pos (sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt (le_max_right s m) ht)))
        (stdGaussPdf_pos t)).ne', lt_of_le_of_lt (le_max_left s m) ht⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
  have hval : ∫ t in Ioi s, (t - m) ^ 2 * stdGaussPdf t =
      (1 - m * (m - s)) * stdNormTail s := by
    have h1 : ∫ t in Ioi s, (t - m) ^ 2 * stdGaussPdf t =
        ∫ t in Ioi s, (t ^ 2 * stdGaussPdf t - 2 * m * (t * stdGaussPdf t) + m ^ 2 * stdGaussPdf t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)
    have h2 : ∫ t in Ioi s, (t ^ 2 * stdGaussPdf t - 2 * m * (t * stdGaussPdf t) + m ^ 2 * stdGaussPdf t) =
        (∫ t in Ioi s, (t ^ 2 * stdGaussPdf t - 2 * m * (t * stdGaussPdf t))) +
        (∫ t in Ioi s, m ^ 2 * stdGaussPdf t) :=
      integral_add (f := fun t => t ^ 2 * stdGaussPdf t - 2 * m * (t * stdGaussPdf t))
        (g := fun t => m ^ 2 * stdGaussPdf t) (hint2.sub (hint1.const_mul (2 * m))) (hint0.const_mul (m ^ 2))
    have h3 : ∫ t in Ioi s, (t ^ 2 * stdGaussPdf t - 2 * m * (t * stdGaussPdf t)) =
        (∫ t in Ioi s, t ^ 2 * stdGaussPdf t) - (∫ t in Ioi s, 2 * m * (t * stdGaussPdf t)) :=
      integral_sub (f := fun t => t ^ 2 * stdGaussPdf t)
        (g := fun t => 2 * m * (t * stdGaussPdf t)) hint2 (hint1.const_mul (2 * m))
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, tail_moment_2 s, tail_moment_1 s]
    have hT : ∫ t in Ioi s, stdGaussPdf t = stdNormTail s := rfl
    rw [hT, ← hm_eq]; ring
  rw [hval] at hpos
  have : 0 < 1 - m * (m - s) := (mul_pos_iff_of_pos_right (stdNormTail_pos s)).mp hpos
  linarith

theorem hasDerivWithinAt_log_invMills_Ici {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => Real.log (invMills t)) (invMills s - s) (Ici 0) s := by
  have hlog := (hasDerivWithinAt_invMills_Ici hs).log (invMills_pos s).ne'
  refine hlog.congr_deriv ?_
  field_simp [(invMills_pos s).ne']

theorem concaveOn_log_invMills :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun s => Real.log (invMills s)) := by
  let g : ℝ → ℝ := fun s => Real.log (invMills s)
  have hanti : AntitoneOn (fun s => invMills s - s) (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => invMills s * (invMills s - s) - 1)
      (convex_Ici 0) ?_ ?_ ?_
    · exact fun s hs => ((hasDerivWithinAt_invMills_Ici hs).sub (hasDerivAt_id s).hasDerivWithinAt).continuousWithinAt
    · intro s hs
      have h0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      exact ((hasDerivWithinAt_invMills_Ici h0).sub (hasDerivAt_id s).hasDerivWithinAt).mono
        interior_subset
    · intro s hs
      have h0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      linarith [sampford_ineq h0]
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hmain : ∀ u v t : ℝ, 0 ≤ u → u ≤ v → 0 ≤ t → t ≤ 1 →
      (1 - t) * g u + t * g v ≤ g ((1 - t) * u + t * v) := by
    intro u v t hu huv ht0 ht1
    by_cases h1 : t = 0
    · subst h1; simp
    by_cases h2 : t = 1
    · subst h2; simp
    by_cases h3 : u = v
    · subst h3; have : (1 - t) * u + t * u = u := by ring
      rw [this]; linarith
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h1)
    have h1t_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 h2]
    have huv_lt : u < v := lt_of_le_of_ne huv h3
    set w := (1 - t) * u + t * v
    have huw : u < w := by dsimp only [w]; nlinarith
    have hwv : w < v := by dsimp only [w]; nlinarith
    have hcont : ∀ p q : ℝ, 0 ≤ p → ContinuousOn g (Icc p q) := fun p q hp =>
      fun s hs => ((hasDerivWithinAt_log_invMills_Ici (hp.trans hs.1)).continuousWithinAt).mono
        (fun z hz => hp.trans hz.1)
    have hderiv_Ioo : ∀ p q : ℝ, 0 ≤ p → ∀ s ∈ Ioo p q,
        HasDerivAt g (invMills s - s) s := by
      intro p q hp s hs
      have hpos : 0 < s := lt_of_le_of_lt hp hs.1
      exact ((hasDerivWithinAt_log_invMills_Ici hpos.le).hasDerivAt (Ici_mem_nhds hpos))
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope g (fun s => invMills s - s) huw
      (hcont u w hu) (hderiv_Ioo u w hu)
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope g (fun s => invMills s - s) hwv
      (hcont w v (hu.trans huw.le)) (hderiv_Ioo w v (hu.trans huw.le))
    have hc12 : c1 ≤ c2 := (hc1.2.trans hc2.1).le
    have hdg : invMills c2 - c2 ≤ invMills c1 - c1 :=
      hanti (hu.trans hc1.1.le) (hu.trans (huw.trans hc2.1).le) hc12
    have hwu : w - u = t * (v - u) := by dsimp only [w]; ring
    have hvw : v - w = (1 - t) * (v - u) := by dsimp only [w]; ring
    have hvu : 0 < v - u := sub_pos.mpr huv_lt
    have h1eq : (g w - g u) / (t * (v - u)) = invMills c1 - c1 := by rw [← hwu]; exact hslope1.symm
    have h2eq : (g v - g w) / ((1 - t) * (v - u)) = invMills c2 - c2 := by rw [← hvw]; exact hslope2.symm
    rw [← h1eq, ← h2eq] at hdg
    have hd1 : 0 < t * (v - u) := mul_pos ht_pos hvu
    have hd2 : 0 < (1 - t) * (v - u) := mul_pos h1t_pos hvu
    rw [div_le_div_iff₀ hd2 hd1] at hdg
    have hlin : (g v - g w) * t ≤ (g w - g u) * (1 - t) := by
      have : ((g v - g w) * t - (g w - g u) * (1 - t)) * (v - u) ≤ 0 := by linarith
      nlinarith
    linarith
  have ha1 : a = 1 - b := by linarith
  subst ha1
  rcases le_or_gt x y with hxy | hyx
  · exact hmain x y b hx0 hxy hb (by linarith)
  · have h := hmain y x (1 - b) hy0 hyx.le ha (by linarith)
    have heq1 : (1 - (1 - b)) * g y + (1 - b) * g x = (1 - b) * g x + b * g y := by ring
    have heq2 : (1 - (1 - b)) * y + (1 - b) * x = (1 - b) * x + b * y := by ring
    rw [heq1, heq2] at h; exact h

end ReverseBrunnMinkowskiLB
