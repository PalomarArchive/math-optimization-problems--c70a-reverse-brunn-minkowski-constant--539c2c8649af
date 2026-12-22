module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReverseBrunnMinkowskiLB.Truncation


open MeasureTheory Real Set

public section

namespace ReverseBrunnMinkowskiLB

@[expose] noncomputable def stdGaussPdf (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

@[expose] noncomputable def hermite2 (x : ℝ) : ℝ :=
  (x ^ 2 - 1) / Real.sqrt 2

lemma stdGaussPdf_pos (x : ℝ) : 0 < stdGaussPdf x := by
  unfold stdGaussPdf
  positivity

lemma stdGaussPdf_neg (x : ℝ) : stdGaussPdf (-x) = stdGaussPdf x := by
  simp [stdGaussPdf]

lemma stdGaussPdf_continuous : Continuous stdGaussPdf := by
  unfold stdGaussPdf; fun_prop

lemma integral_exp_neg_half_sq :
    ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) =
      (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; ring_nf
  rw [heq, integral_gaussian (1 / 2 : ℝ)]
  field_simp

theorem integral_stdGaussPdf : ∫ x : ℝ, stdGaussPdf x = 1 := by
  unfold stdGaussPdf
  rw [integral_const_mul, integral_exp_neg_half_sq]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma integrable_stdGaussPdf : Integrable stdGaussPdf := by
  unfold stdGaussPdf
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (h.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
  ring_nf

lemma integral_odd_mul_stdGaussPdf {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x : ℝ, f x * stdGaussPdf x = 0 := by
  have hneg : ∫ x : ℝ, f (-x) * stdGaussPdf (-x) = ∫ x : ℝ, f x * stdGaussPdf x :=
    MeasureTheory.integral_neg_eq_self (fun x => f x * stdGaussPdf x) volume
  have heq : (fun x : ℝ => f (-x) * stdGaussPdf (-x)) = (fun x : ℝ => -(f x * stdGaussPdf x)) := by
    ext x; rw [hodd x, stdGaussPdf_neg x]; ring
  rw [heq, integral_neg] at hneg
  linarith

theorem gauss_moment_1 : ∫ x : ℝ, x * stdGaussPdf x = 0 :=
  integral_odd_mul_stdGaussPdf (fun _ => rfl)

theorem gauss_moment_3 : ∫ x : ℝ, x ^ 3 * stdGaussPdf x = 0 :=
  integral_odd_mul_stdGaussPdf (fun x => by ring)

lemma integral_even_pow_exp_neg_half_sq (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) =
      2 * (1 / 2 : ℝ) ^ (-((2 * m : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((2 * m : ℝ) + 1) / 2) := by
  have heven : ∀ x : ℝ, (-x) ^ (2 * m) * Real.exp (-((-x) ^ 2 / 2)) =
      x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) := by
    intro x; rw [neg_sq, pow_mul, neg_sq, ← pow_mul]
  have hsplit : ∫ x : ℝ, x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) := by
    have h := integral_comp_abs (f := fun x : ℝ => x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)))
    have h2 : (fun x : ℝ => |x| ^ (2 * m) * Real.exp (-(|x| ^ 2 / 2))) =
        (fun x : ℝ => x ^ (2 * m) * Real.exp (-(x ^ 2 / 2))) := by
      ext x; rw [sq_abs, pow_mul, sq_abs, ← pow_mul]
    rw [h2] at h
    exact h
  rw [hsplit]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (2 * m : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by linarith [show (0 : ℝ) ≤ 2 * m by positivity]) (by norm_num)
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ (2 * m) * Real.exp (-(x ^ 2 / 2)) =
      ∫ x in Ioi (0 : ℝ), x ^ (2 * m : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hxp : 0 < x := hx
    rw [Real.rpow_two, show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) by ring]
    congr 1
    rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hcongr, hgam]; ring

theorem gauss_moment_2 : ∫ x : ℝ, x ^ 2 * stdGaussPdf x = 1 := by
  have h := integral_even_pow_exp_neg_half_sq 1
  simp only [Nat.cast_one, mul_one] at h
  have hG : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    have := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = ((2 : ℝ) + 1) / 2 by ring] at this
    rw [this, Real.Gamma_one_half_eq]
  have hpow : (1 / 2 : ℝ) ^ (-((2 : ℝ) + 1) / 2) = 2 * Real.sqrt 2 := by
    rw [show -((2 : ℝ) + 1) / 2 = -(3 / 2 : ℝ) by ring, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hG, hpow] at h
  unfold stdGaussPdf
  have hpull : ∫ x : ℝ, x ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hpull, h, Real.sqrt_mul (by norm_num)]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hs2.ne', hsp.ne']

theorem gauss_moment_4 : ∫ x : ℝ, x ^ 4 * stdGaussPdf x = 3 := by
  have h := integral_even_pow_exp_neg_half_sq 2
  have hG : Real.Gamma (((2 * (2 : ℕ) : ℝ) + 1) / 2) = (3 / 4) * Real.sqrt Real.pi := by
    have h1 := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
    have h2 := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
    rw [show (3 / 2 : ℝ) + 1 = ((2 * (2 : ℕ) : ℝ) + 1) / 2 by push_cast; ring] at h1
    rw [show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by ring] at h2
    rw [h1, h2, Real.Gamma_one_half_eq]; ring
  have hpow : (1 / 2 : ℝ) ^ (-((2 * (2 : ℕ) : ℝ) + 1) / 2) = 4 * Real.sqrt 2 := by
    rw [show -((2 * (2 : ℕ) : ℝ) + 1) / 2 = -(5 / 2 : ℝ) by push_cast; ring,
        one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by ring, Real.rpow_add (by norm_num),
        Real.rpow_two, Real.sqrt_eq_rpow]
    norm_num
  rw [hG, hpow] at h
  unfold stdGaussPdf
  have hpull : ∫ x : ℝ, x ^ 4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 4 * Real.exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [hpull, h, Real.sqrt_mul (by norm_num)]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hs2.ne', hsp.ne']

lemma integrable_pow_mul_stdGaussPdf (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * stdGaussPdf x) := by
  have h4 : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-(x ^ 2 / 2))) := by
    have hdom : Integrable (fun x : ℝ => (1 + (4 * (k : ℝ)) ^ k) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsplit : Real.exp (-(x ^ 2 / 2)) =
        Real.exp (-(x ^ 2 / 4)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hbound : |x| ^ k ≤ (1 + (4 * (k : ℝ)) ^ k) * Real.exp (x ^ 2 / 4) := by
      by_cases hx : |x| ≤ 1
      · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        have h2 : (1 : ℝ) ≤ Real.exp (x ^ 2 / 4) := Real.one_le_exp (by positivity)
        have h3 : (0 : ℝ) ≤ (4 * (k : ℝ)) ^ k := by positivity
        nlinarith
      · push Not at hx
        have hx2 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
        have he : x ^ 2 / (4 * (k : ℝ)) ≤ Real.exp (x ^ 2 / (4 * (k : ℝ))) := by
          linarith [Real.add_one_le_exp (x ^ 2 / (4 * (k : ℝ)))]
        by_cases hk : k = 0
        · subst hk; simp; linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ x ^ 2 / 4)]
        · have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
          have hpow : (x ^ 2 / (4 * (k : ℝ))) ^ k ≤ Real.exp (x ^ 2 / 4) := by
            calc (x ^ 2 / (4 * (k : ℝ))) ^ k
                ≤ (Real.exp (x ^ 2 / (4 * (k : ℝ)))) ^ k := pow_le_pow_left₀ (by positivity) he k
              _ = Real.exp ((k : ℝ) * (x ^ 2 / (4 * (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
              _ = Real.exp (x ^ 2 / 4) := by congr 1; field_simp [hkp.ne']
          have hxpow : |x| ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg x) hx2 k
          have hdiv : (x ^ 2) ^ k = (4 * (k : ℝ)) ^ k * (x ^ 2 / (4 * (k : ℝ))) ^ k := by
            rw [← mul_pow]; congr 1; field_simp [hkp.ne']
          rw [hdiv] at hxpow
          calc |x| ^ k ≤ (4 * (k : ℝ)) ^ k * (x ^ 2 / (4 * (k : ℝ))) ^ k := hxpow
            _ ≤ (4 * (k : ℝ)) ^ k * Real.exp (x ^ 2 / 4) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ ≤ (1 + (4 * (k : ℝ)) ^ k) * Real.exp (x ^ 2 / 4) := by
                nlinarith [Real.exp_pos (x ^ 2 / 4)]
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(x ^ 2 / 4))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  refine (h4.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
    (((continuous_pow k).mul stdGaussPdf_continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  unfold stdGaussPdf
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
      abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by ring)

theorem gauss_expect_hermite2 : ∫ x : ℝ, hermite2 x * stdGaussPdf x = 0 := by
  unfold hermite2
  have heq : (fun x : ℝ => (x ^ 2 - 1) / Real.sqrt 2 * stdGaussPdf x) =
      (fun x : ℝ => (Real.sqrt 2)⁻¹ * (x ^ 2 * stdGaussPdf x - stdGaussPdf x)) := by
    ext x; ring
  rw [heq, integral_const_mul, integral_sub (integrable_pow_mul_stdGaussPdf 2) integrable_stdGaussPdf,
      gauss_moment_2, integral_stdGaussPdf]
  ring

theorem gauss_expect_hermite2_sq : ∫ x : ℝ, hermite2 x ^ 2 * stdGaussPdf x = 1 := by
  unfold hermite2
  have heq : (fun x : ℝ => ((x ^ 2 - 1) / Real.sqrt 2) ^ 2 * stdGaussPdf x) =
      (fun x : ℝ => (1 / 2 : ℝ) * (x ^ 4 * stdGaussPdf x - 2 * (x ^ 2 * stdGaussPdf x) + stdGaussPdf x)) := by
    ext x
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hi4 := integrable_pow_mul_stdGaussPdf 4
  have hi2 := (integrable_pow_mul_stdGaussPdf 2).const_mul (2 : ℝ)
  have hi0 := integrable_stdGaussPdf
  rw [heq, integral_const_mul,
      integral_add (f := fun a => a ^ 4 * stdGaussPdf a - 2 * (a ^ 2 * stdGaussPdf a)) (hi4.sub hi2) hi0,
      integral_sub (f := fun a => a ^ 4 * stdGaussPdf a) hi4 hi2,
      integral_const_mul, gauss_moment_4, gauss_moment_2, integral_stdGaussPdf]
  norm_num

theorem cond_expect_hermite2 {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (x : ℝ) :
    ∫ y : ℝ, hermite2 (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y =
      ρ ^ 2 * hermite2 x := by
  set s := Real.sqrt (1 - ρ ^ 2)
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have heq : (fun y : ℝ => hermite2 (ρ * x + s * y) * stdGaussPdf y) =
      (fun y : ℝ => (Real.sqrt 2)⁻¹ *
        ((ρ ^ 2 * x ^ 2 - 1) * stdGaussPdf y +
          (2 * ρ * x * s) * (y * stdGaussPdf y) +
          s ^ 2 * (y ^ 2 * stdGaussPdf y))) := by
    ext y; unfold hermite2; ring
  have hi0 := integrable_stdGaussPdf.const_mul (ρ ^ 2 * x ^ 2 - 1)
  have hi1 : Integrable (fun a : ℝ => (2 * ρ * x * s) * (a * stdGaussPdf a)) := by
    simpa [pow_one] using (integrable_pow_mul_stdGaussPdf 1).const_mul (2 * ρ * x * s)
  have hi2 := (integrable_pow_mul_stdGaussPdf 2).const_mul (s ^ 2)
  rw [heq, integral_const_mul,
      integral_add (f := fun a => (ρ ^ 2 * x ^ 2 - 1) * stdGaussPdf a + (2 * ρ * x * s) * (a * stdGaussPdf a))
        (hi0.add hi1) hi2,
      integral_add (f := fun a => (ρ ^ 2 * x ^ 2 - 1) * stdGaussPdf a) hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_stdGaussPdf, gauss_moment_1, gauss_moment_2, hs2]
  unfold hermite2; ring

theorem gauss_corr_hermite2 {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    ∫ x : ℝ, (∫ y : ℝ, hermite2 x * hermite2 (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) *
        stdGaussPdf y) * stdGaussPdf x = ρ ^ 2 := by
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, hermite2 x * hermite2 (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y =
        ρ ^ 2 * hermite2 x ^ 2 := by
    intro x
    have heq : (fun y : ℝ => hermite2 x * hermite2 (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) =
        (fun y : ℝ => hermite2 x * (hermite2 (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y)) := by
      ext y; ring
    rw [heq, integral_const_mul, cond_expect_hermite2 hρ x]; ring
  simp_rw [hinner]
  have heq2 : (fun x : ℝ => ρ ^ 2 * hermite2 x ^ 2 * stdGaussPdf x) =
      (fun x : ℝ => ρ ^ 2 * (hermite2 x ^ 2 * stdGaussPdf x)) := by ext x; ring
  rw [heq2, integral_const_mul, gauss_expect_hermite2_sq, mul_one]

theorem parseval_mehler_algebraic_lb {f01 f21 r1 f02 f22 r2 rsq c : ℝ}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hc : |c| ≤ rsq ^ 2 * Real.sqrt (r1 * r2)) :
    (f01 - f02) ^ 2 + (f21 - f22) ^ 2 + (Real.sqrt r1 - Real.sqrt r2) ^ 2 +
      2 * f21 * f22 * (1 - rsq) + 2 * Real.sqrt (r1 * r2) * (1 - rsq ^ 2) ≤
    (f01 - f02) ^ 2 + (f21 ^ 2 + f22 ^ 2 - 2 * rsq * f21 * f22) + (r1 + r2 - 2 * c) := by
  have hc_le : c ≤ rsq ^ 2 * Real.sqrt (r1 * r2) := le_trans (le_abs_self c) hc
  have hsq_id : (Real.sqrt r1 - Real.sqrt r2) ^ 2 =
      r1 + r2 - 2 * Real.sqrt (r1 * r2) := by
    rw [sub_sq, Real.sq_sqrt hr1, Real.sq_sqrt hr2, Real.sqrt_mul hr1]; ring
  rw [hsq_id]; linarith

end ReverseBrunnMinkowskiLB
