module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Reverse Brunn-Minkowski Constant (`C_{70a}`) — Challenge Statement

A centrally symmetric convex body in `ℝⁿ` is a compact convex set `K` with nonempty interior
such that `-x ∈ K` whenever `x ∈ K`. A constant `C > 0` is admissible for Milman's reverse
Brunn-Minkowski inequality if for every `n ≥ 1` and every pair of centrally symmetric convex
bodies `B₁, B₂ ⊂ ℝⁿ`, there exists a linear map `u : ℝⁿ →ₗ[ℝ] ℝⁿ` with `|det u| = 1`
satisfying

  `|u(B₁) + B₂|^{1/n} ≤ C (|B₁|^{1/n} + |B₂|^{1/n})`,

where `|·|` denotes `n`-dimensional Lebesgue measure (`MeasureTheory.volume`).

This file states the lower bound `120281 / 100000 ≤ C` (`1.20281 ≤ C_{70a}`).
-/

@[expose] public section

open scoped Pointwise

namespace ReverseBrunnMinkowskiLB

/-- A centrally symmetric convex body in `ℝⁿ`. -/
def IsSymmConvexBody (n : ℕ) (K : Set (Fin n → ℝ)) : Prop :=
  IsCompact K ∧
  Convex ℝ K ∧
  (interior K).Nonempty ∧
  ∀ x ∈ K, -x ∈ K

/-- The admissibility predicate for constants `C > 0` in Milman's reverse Brunn-Minkowski inequality. -/
def AdmissibleRBM (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (B₁ B₂ : Set (Fin n → ℝ)),
      IsSymmConvexBody n B₁ →
      IsSymmConvexBody n B₂ →
      ∃ u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
        |LinearMap.det u| = 1 ∧
        (MeasureTheory.volume (u '' B₁ + B₂)).toReal ^ (1 / (n : ℝ)) ≤
          C * ((MeasureTheory.volume B₁).toReal ^ (1 / (n : ℝ)) +
               (MeasureTheory.volume B₂).toReal ^ (1 / (n : ℝ)))

/-- Main lower bound theorem: every admissible constant satisfies `120281 / 100000 ≤ C`. -/
theorem reverse_brunn_minkowski_ge (C : ℝ) (hC : AdmissibleRBM C) :
    (120281 : ℝ) / 100000 ≤ C := by
  sorry

end ReverseBrunnMinkowskiLB
