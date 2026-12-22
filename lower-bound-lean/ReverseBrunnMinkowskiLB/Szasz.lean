module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.ZonotopeReduction


open scoped BigOperators Matrix
open Matrix Finset

public section

namespace ReverseBrunnMinkowskiLB

lemma posDef_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    0 < A i i := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (x := Pi.single i (1 : ℝ)) (by
    intro h0; have := congrFun h0 i; simp at this)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

lemma schur_det_fin_succ {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) :
    let d := A 0 0
    let v : Fin n → ℝ := fun i => A 0 i.succ
    let B : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
    let S : Matrix (Fin n) (Fin n) ℝ := B - d⁻¹ • Matrix.vecMulVec v v
    0 < d ∧ S.PosDef ∧ A.det = d * S.det := by
  intro d v B S
  have hd : 0 < d := posDef_diag_pos hA 0
  have hsym : ∀ i : Fin n, A i.succ 0 = A 0 i.succ := by
    intro i
    have h := congrFun (congrFun hA.isHermitian 0) i.succ
    simpa using h
  have hS_herm : S.IsHermitian := by
    ext i j
    have hB : B j i = B i j := by
      have h := congrFun (congrFun hA.isHermitian i.succ) j.succ
      simpa [B] using h
    simp [S, Matrix.vecMulVec_apply, hB]
    left; ring
  have hS_pos : S.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hS_herm, ?_⟩
    intro x hx
    let y : Fin (n + 1) → ℝ := Fin.cons (-d⁻¹ * (v ⬝ᵥ x)) x
    have hy : y ≠ 0 := by
      intro hy0; apply hx; ext i
      have := congrFun hy0 i.succ
      simpa [y] using this
    have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy
    have heq : star y ⬝ᵥ A.mulVec y = star x ⬝ᵥ S.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, star_trivial, y, Fin.cons_zero,
        Fin.cons_succ]
      have h0 : ∑ i : Fin n, A 0 i.succ * x i = v ⬝ᵥ x := rfl
      have hcol : ∀ i : Fin n, A i.succ 0 * (-d⁻¹ * (v ⬝ᵥ x)) + ∑ j : Fin n, A i.succ j.succ * x j =
          v i * (-d⁻¹ * (v ⬝ᵥ x)) + ∑ j : Fin n, B i j * x j := by
        intro i; rw [hsym i]; rfl
      have hLHS :
          (-d⁻¹ * (v ⬝ᵥ x)) * (d * (-d⁻¹ * (v ⬝ᵥ x)) + ∑ i : Fin n, A 0 i.succ * x i) +
            ∑ i : Fin n, x i * (A i.succ 0 * (-d⁻¹ * (v ⬝ᵥ x)) + ∑ j : Fin n, A i.succ j.succ * x j) =
          (∑ i : Fin n, x i * ∑ j : Fin n, B i j * x j) - d⁻¹ * (v ⬝ᵥ x) ^ 2 := by
        simp_rw [hcol, mul_add, Finset.sum_add_distrib]
        have hdot : ∑ i : Fin n, x i * (v i * (-d⁻¹ * (v ⬝ᵥ x))) = -d⁻¹ * (v ⬝ᵥ x) ^ 2 := by
          calc ∑ i : Fin n, x i * (v i * (-d⁻¹ * (v ⬝ᵥ x)))
              = (∑ i : Fin n, x i * v i) * (-d⁻¹ * (v ⬝ᵥ x)) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
            _ = (v ⬝ᵥ x) * (-d⁻¹ * (v ⬝ᵥ x)) := by
                congr 1; simp [dotProduct, mul_comm]
            _ = -d⁻¹ * (v ⬝ᵥ x) ^ 2 := by ring
        rw [hdot, h0]
        field_simp [hd.ne']
        ring
      have hRHS : ∑ i : Fin n, x i * ∑ j : Fin n, S i j * x j =
          (∑ i : Fin n, x i * ∑ j : Fin n, B i j * x j) - d⁻¹ * (v ⬝ᵥ x) ^ 2 := by
        simp only [S, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          sub_mul, Finset.sum_sub_distrib, mul_sub]
        congr 1
        calc ∑ i : Fin n, x i * ∑ j : Fin n, d⁻¹ * (v i * v j) * x j
            = ∑ i : Fin n, d⁻¹ * (x i * v i) * (∑ j : Fin n, v j * x j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by ring)
          _ = d⁻¹ * (∑ i : Fin n, x i * v i) * (v ⬝ᵥ x) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
          _ = d⁻¹ * (v ⬝ᵥ x) ^ 2 := by
              have : ∑ i : Fin n, x i * v i = v ⬝ᵥ x := by simp [dotProduct, mul_comm]
              rw [this]; ring
      change (-d⁻¹ * (v ⬝ᵥ x)) * (d * (-d⁻¹ * (v ⬝ᵥ x)) + ∑ i : Fin n, A 0 i.succ * x i) +
          ∑ i : Fin n, x i * (A i.succ 0 * (-d⁻¹ * (v ⬝ᵥ x)) + ∑ j : Fin n, A i.succ j.succ * x j) =
        ∑ i : Fin n, x i * ∑ j : Fin n, S i j * x j
      rw [hLHS, hRHS]
    linarith
  have hdet : A.det = d * S.det := by
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
      if i = j then 1
      else if i ≠ 0 ∧ j = 0 then -d⁻¹ * A i 0
      else 0
    have hL_det : L.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h0 : L 0 0 = 1 := by simp [L]
      have hrow0 : ∀ x : Fin n, L 0 x.succ = 0 := by
        intro x; have hne : (0 : Fin (n + 1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
        simp [L, hne]
      have hsub : L.submatrix Fin.succ Fin.succ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        change L i.succ j.succ = (1 : Matrix (Fin n) (Fin n) ℝ) i j
        simp [L, Matrix.one_apply, Fin.succ_ne_zero]
      simp only [h0, hrow0, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hsub, Matrix.det_one]
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := L * A
    have hM_det : M.det = A.det := by simp [M, Matrix.det_mul, hL_det]
    have hM00 : M 0 0 = d := by
      change ∑ k : Fin (n + 1), L 0 k * A k 0 = d
      rw [Fin.sum_univ_succ]
      have hsum0 : ∑ k : Fin n, L 0 k.succ * A k.succ 0 = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp [L, hne]
      rw [hsum0]; simp [L, d]
    have hM_col0 : ∀ i : Fin n, M i.succ 0 = 0 := by
      intro i
      change ∑ k : Fin (n + 1), L i.succ k * A k 0 = 0
      rw [Fin.sum_univ_succ]
      have hsum : ∑ j : Fin n, L i.succ j.succ * A j.succ 0 = A i.succ 0 := by
        simp [L]
      have h0 : L i.succ 0 * A 0 0 = -d⁻¹ * A i.succ 0 * d := by
        simp [L, d]
      rw [hsum, h0]
      field_simp [hd.ne']
      ring
    have hM_sub : ∀ i j : Fin n, M i.succ j.succ = S i j := by
      intro i j
      change ∑ k : Fin (n + 1), L i.succ k * A k j.succ = S i j
      rw [Fin.sum_univ_succ]
      have hsum : ∑ k : Fin n, L i.succ k.succ * A k.succ j.succ = B i j := by
        simp [L, B]
      have h0 : L i.succ 0 * A 0 j.succ = -d⁻¹ * A i.succ 0 * A 0 j.succ := by
        simp [L]
      rw [hsum, h0, hsym i]
      simp [S, Matrix.vecMulVec_apply, v]; ring
    rw [← hM_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hM00, hM_col0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
      pow_zero, one_mul, Fin.succAbove_zero]
    congr 1
    have hsub_eq : M.submatrix Fin.succ Fin.succ = S := by
      ext i j; exact hM_sub i j
    exact congrArg Matrix.det hsub_eq
  exact ⟨hd, hS_pos, hdet⟩

theorem hadamard_det_le_prod_diag :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.PosDef →
      A.det ≤ ∏ i : Fin n, A i i
  | 0, A, _ => by simp
  | n + 1, A, hA => by
    obtain ⟨hd, hS, hdet⟩ := schur_det_fin_succ hA
    have ih := hadamard_det_le_prod_diag hS
    rw [hdet, Fin.prod_univ_succ]
    have hdiag : ∀ i : Fin n,
        (A.submatrix Fin.succ Fin.succ -
          (A 0 0)⁻¹ • Matrix.vecMulVec (fun j : Fin n => A 0 j.succ) (fun j : Fin n => A 0 j.succ)) i i ≤
          A i.succ i.succ := by
      intro i
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      have : 0 ≤ (A 0 0)⁻¹ * (A 0 i.succ * A 0 i.succ) :=
        mul_nonneg (inv_nonneg.mpr hd.le) (mul_self_nonneg _)
      linarith
    have hprod_le :
        ∏ i : Fin n, (A.submatrix Fin.succ Fin.succ -
            (A 0 0)⁻¹ • Matrix.vecMulVec (fun j : Fin n => A 0 j.succ) (fun j : Fin n => A 0 j.succ)) i i ≤
        ∏ i : Fin n, A i.succ i.succ := by
      let f : Fin n → ℝ := fun i =>
        (A.submatrix Fin.succ Fin.succ -
          (A 0 0)⁻¹ • Matrix.vecMulVec (fun j : Fin n => A 0 j.succ) (fun j : Fin n => A 0 j.succ)) i i
      have hgen : ∀ t : Finset (Fin n), ∏ i ∈ t, f i ≤ ∏ i ∈ t, A i.succ i.succ := by
        intro t; induction t using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hdiag a) ih (Finset.prod_nonneg (fun i _ => (posDef_diag_pos hS i).le))
            (by linarith [posDef_diag_pos hS a, hdiag a])
      exact hgen Finset.univ
    exact mul_le_mul_of_nonneg_left (ih.trans hprod_le) hd.le

end ReverseBrunnMinkowskiLB
