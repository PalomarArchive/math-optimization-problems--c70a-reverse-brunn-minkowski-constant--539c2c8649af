module

public import ReverseBrunnMinkowskiLB.SzaszFull
public import ReverseBrunnMinkowskiLB.ZonotopeReduction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.SampfordConcavity


open scoped BigOperators Matrix
open Matrix Finset

public section

namespace ReverseBrunnMinkowskiLB

theorem sum_sqrt_minorDet_ge_choose {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hdet : 1 ≤ A.det) :
    (Nat.choose n m : ℝ) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, Real.sqrt (minorDet A S) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard m
  have hcard : P.card = Nat.choose n m := by
    simp [P, Finset.card_powersetCard]
  have hne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Nat.choose n m = 0 := by rw [← hcard, hemp]; simp
    have hpos : 0 < Nat.choose n m := Nat.choose_pos hmn
    omega
  have hprod : 1 ≤ ∏ S ∈ P, minorDet A S :=
    (one_le_pow₀ hdet).trans (szasz_ineq n m hm hmn A hA)
  have h := am_gm_sqrt_sum P hne (minorDet A) (fun S _ => (minorDet_pos hA S).le) hprod
  rwa [hcard] at h

theorem gram_sum_sqrt_minorDet_ge_choose {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hdet : |U.det| = 1) :
    (Nat.choose n m : ℝ) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, Real.sqrt (minorDet (Uᵀ * U) S) := by
  have hU_ne : U.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  have hG_det : (Uᵀ * U).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    have := congrArg (fun x : ℝ => x ^ 2) hdet
    simpa [sq_abs] using this
  have hG_herm : (Uᵀ * U).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hG_pos : (Uᵀ * U).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hG_herm, ?_⟩
    intro x hx
    have hUx_ne : U.mulVec x ≠ 0 := by
      intro h0
      have hinv := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU_ne)
      have : x = 0 := by
        calc x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
          _ = (U⁻¹ * U).mulVec x := by rw [hinv]
          _ = U⁻¹.mulVec (U.mulVec x) := (Matrix.mulVec_mulVec x U⁻¹ U).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hx this
    have hquad : star x ⬝ᵥ (Uᵀ * U).mulVec x = ∑ i : Fin n, (U.mulVec x i) ^ 2 := by
      calc star x ⬝ᵥ (Uᵀ * U).mulVec x
          = x ⬝ᵥ Uᵀ.mulVec (U.mulVec x) := by rw [Matrix.mulVec_mulVec, star_trivial]
        _ = (U.mulVec x) ⬝ᵥ (U.mulVec x) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ i : Fin n, (U.mulVec x i) ^ 2 := by simp [dotProduct, sq]
    rw [hquad]
    have hex : ∃ i : Fin n, U.mulVec x i ≠ 0 := by
      by_contra h; push Not at h; apply hUx_ne; ext i; exact h i
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  exact sum_sqrt_minorDet_ge_choose hm hmn hG_pos (by linarith)

end ReverseBrunnMinkowskiLB
