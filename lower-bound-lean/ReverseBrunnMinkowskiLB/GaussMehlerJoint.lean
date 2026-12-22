module

public import ReverseBrunnMinkowskiLB.GaussianMehler
public import ReverseBrunnMinkowskiLB.ContinuousCertBridge
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.B4ExpQuadSound


open scoped BigOperators
open Real MeasureTheory Set

public section

namespace ReverseBrunnMinkowskiLB

theorem even_gauss_expect_mul_id {z : ℝ → ℝ} (heven : ∀ x, z (-x) = z x) :
    ∫ x : ℝ, (z x * x) * stdGaussPdf x = 0 :=
  integral_odd_mul_stdGaussPdf (fun x => by rw [heven x]; ring)

theorem even_gauss_expect_mul_cube {z : ℝ → ℝ} (heven : ∀ x, z (-x) = z x) :
    ∫ x : ℝ, (z x * x ^ 3) * stdGaussPdf x = 0 :=
  integral_odd_mul_stdGaussPdf (fun x => by rw [heven x]; ring)

theorem mehler_diff_sq_identity (f01 f21 f02 f22 r1sq r2sq covR rsq : ℝ) :
    (f01 - f02) ^ 2 + (f21 ^ 2 + f22 ^ 2 - 2 * f21 * f22 * rsq) + (r1sq + r2sq - 2 * covR) =
      (f01 - f02) ^ 2 + (f21 - f22) ^ 2 + 2 * f21 * f22 * (1 - rsq) + (r1sq + r2sq - 2 * covR) := by
  ring

theorem mehler_diff_sq_ge_klb {f01 f21 f02 f22 r1sq r2sq covR rsq : ℝ}
    (hr1 : 0 ≤ r1sq) (hr2 : 0 ≤ r2sq)
    (hcov : covR ≤ rsq ^ 2 * Real.sqrt (r1sq * r2sq)) :
    (f01 - f02) ^ 2 + (f21 - f22) ^ 2 + (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2 +
      2 * f21 * f22 * (1 - rsq) + 2 * Real.sqrt (r1sq * r2sq) * (1 - rsq ^ 2) ≤
    (f01 - f02) ^ 2 + (f21 ^ 2 + f22 ^ 2 - 2 * f21 * f22 * rsq) + (r1sq + r2sq - 2 * covR) := by
  have hsq : (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2 + 2 * Real.sqrt (r1sq * r2sq) = r1sq + r2sq := by
    rw [sub_sq, Real.sq_sqrt hr1, Real.sq_sqrt hr2, Real.sqrt_mul hr1]
    ring
  linarith

theorem gauss_var_midpoint_shift (z : ℝ → ℝ) (μ : ℝ)
    (hz1 : Integrable (fun x => z x * stdGaussPdf x))
    (hz2 : Integrable (fun x => z x ^ 2 * stdGaussPdf x)) :
    let f0 := ∫ x : ℝ, z x * stdGaussPdf x
    (∫ x : ℝ, (z x - μ) ^ 2 * stdGaussPdf x) - (f0 - μ) ^ 2 =
      (∫ x : ℝ, z x ^ 2 * stdGaussPdf x) - f0 ^ 2 := by
  intro f0
  have hfun : (fun x : ℝ => (z x - μ) ^ 2 * stdGaussPdf x) =
      fun x : ℝ => (z x ^ 2 * stdGaussPdf x - 2 * μ * (z x * stdGaussPdf x)) + μ ^ 2 * stdGaussPdf x := by
    ext x; ring
  rw [hfun,
      integral_add (f := fun x => z x ^ 2 * stdGaussPdf x - 2 * μ * (z x * stdGaussPdf x))
        (g := fun x => μ ^ 2 * stdGaussPdf x) (hz2.sub (hz1.const_mul (2 * μ)))
        (integrable_stdGaussPdf.const_mul (μ ^ 2)),
      integral_sub (f := fun x => z x ^ 2 * stdGaussPdf x)
        (g := fun x => 2 * μ * (z x * stdGaussPdf x)) hz2 (hz1.const_mul (2 * μ)),
      integral_const_mul, integral_const_mul, integral_stdGaussPdf]
  dsimp only [f0]; ring

end ReverseBrunnMinkowskiLB
