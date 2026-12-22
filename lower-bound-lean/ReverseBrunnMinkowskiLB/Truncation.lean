module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Basic
import ReverseBrunnMinkowskiLB.ScalarC2pt


open scoped BigOperators Matrix
open Matrix Real Finset

public section

namespace ReverseBrunnMinkowskiLB

structure IsParsevalFrame {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) : Prop where
  c_nonneg : ∀ i, 0 ≤ c i
  u_norm_sq : ∀ i, ∑ a : Fin k, u i a ^ 2 = 1
  resolution : ∑ i : Fin n, c i • vecMulVec (u i) (u i) = (1 : Matrix (Fin k) (Fin k) ℝ)

lemma IsParsevalFrame.c_le_one {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (i : Fin n) : c i ≤ 1 := by
  have h1 : star (u i) ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (u i) = 1 := by
    simpa [dotProduct, sq] using hP.u_norm_sq i
  have h2 : ∑ j : Fin n, c j * (∑ a : Fin k, u i a * u j a) ^ 2 = 1 := by
    rw [← h1, ← hP.resolution]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcomm : u j ⬝ᵥ u i = u i ⬝ᵥ u j := dotProduct_comm _ _
    have hdot : ∑ a : Fin k, u i a * u j a = u i ⬝ᵥ u j := rfl
    rw [hcomm, hdot, sq]
    rfl
  have hterm_le : c i * (∑ a : Fin k, u i a * u i a) ^ 2 ≤
      ∑ j : Fin n, c j * (∑ a : Fin k, u i a * u j a) ^ 2 :=
    Finset.single_le_sum (f := fun j => c j * (∑ a : Fin k, u i a * u j a) ^ 2)
      (fun j _ => mul_nonneg (hP.c_nonneg j) (sq_nonneg _)) (Finset.mem_univ i)
  have hself : ∑ a : Fin k, u i a * u i a = 1 := by simpa [sq] using hP.u_norm_sq i
  rw [hself, one_pow, mul_one, h2] at hterm_le
  exact hterm_le

@[expose] noncomputable def frameMat {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ))
    (s : Fin n → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ i : Fin n, (c i * s i) • vecMulVec (u i) (u i)

@[expose] noncomputable def phiDet {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ))
    (s : Fin n → ℝ) : ℝ :=
  Real.log (frameMat c u s).det - ∑ i : Fin n, c i * Real.log (s i)

lemma rpow_le_one_add_mul_sub_one {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 < x) :
    x ^ c ≤ 1 + c * (x - 1) := by
  have := Real.geom_mean_le_arith_mean2_weighted hc0 (sub_nonneg.mpr hc1) hx.le zero_le_one
    (by ring : c + (1 - c) = 1)
  simp only [Real.one_rpow, mul_one] at this
  linarith

lemma frameMat_isHermitian {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) (s : Fin n → ℝ) :
    (frameMat c u s).IsHermitian := by
  unfold frameMat
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.sum_apply, vecMulVec_apply, mul_comm, mul_left_comm]

lemma frameMat_quad {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ))
    (s : Fin n → ℝ) (v : Fin k → ℝ) :
    star v ⬝ᵥ (frameMat c u s).mulVec v = ∑ i : Fin n, c i * s i * (∑ a : Fin k, v a * u i a) ^ 2 := by
  unfold frameMat
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, vecMulVec_mulVec,
    dotProduct_smul, smul_eq_mul, star_trivial]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hcomm : u i ⬝ᵥ v = ∑ a : Fin k, v a * u i a := by simp [dotProduct, mul_comm]
  have hcomm2 : v ⬝ᵥ u i = ∑ a : Fin k, v a * u i a := rfl
  simp [hcomm, hcomm2, sq, mul_assoc]

lemma frameMat_quad_ge {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {s : Fin n → ℝ} {m : ℝ} (hs : ∀ i, m ≤ s i) (v : Fin k → ℝ) :
    m * (∑ a : Fin k, v a ^ 2) ≤ star v ⬝ᵥ (frameMat c u s).mulVec v := by
  rw [frameMat_quad]
  have h1 : star v ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec v = ∑ a : Fin k, v a ^ 2 := by
    simp [dotProduct, sq]
  have hsum : ∑ i : Fin n, c i * (∑ a : Fin k, v a * u i a) ^ 2 = ∑ a : Fin k, v a ^ 2 := by
    rw [← h1, ← hP.resolution]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1; rw [sq]; congr 1
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs i) (hP.c_nonneg i))
    (sq_nonneg (∑ a : Fin k, v a * u i a))
  linarith

lemma frameMat_quad_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {s : Fin n → ℝ} {M : ℝ} (hs : ∀ i, s i ≤ M) (v : Fin k → ℝ) :
    star v ⬝ᵥ (frameMat c u s).mulVec v ≤ M * (∑ a : Fin k, v a ^ 2) := by
  rw [frameMat_quad]
  have h1 : star v ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec v = ∑ a : Fin k, v a ^ 2 := by
    simp [dotProduct, sq]
  have hsum : ∑ i : Fin n, c i * (∑ a : Fin k, v a * u i a) ^ 2 = ∑ a : Fin k, v a ^ 2 := by
    rw [← h1, ← hP.resolution]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1; rw [sq]; congr 1
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs i) (hP.c_nonneg i))
    (sq_nonneg (∑ a : Fin k, v a * u i a))
  linarith

lemma frameMat_posDef {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    (frameMat c u s).PosDef := by
  refine ⟨frameMat_isHermitian c u s, fun v hv => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have : (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simpa using hP.resolution.symm
    exfalso; apply hv; ext a
    have := congr_fun (congr_fun this a) a
    simp at this
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
    have hm : 0 < s i0 := hs i0
    have hge := frameMat_quad_ge hP (fun i => hi0 i (Finset.mem_univ i)) v
    have hvn : 0 < ∑ a : Fin k, v a ^ 2 := by
      have : ∃ a, v a ≠ 0 := by
        by_contra h; push Not at h; exact hv (Finsupp.ext (fun a => h a))
      obtain ⟨a0, ha0⟩ := this
      exact Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a0, Finset.mem_univ a0, sq_pos_of_ne_zero ha0⟩
    have hsum_eq : (v.sum fun i xi => v.sum fun j xj => star xi * frameMat c u s i j * xj) =
        star ⇑v ⬝ᵥ (frameMat c u s).mulVec ⇑v := by
      simp [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hsum_eq]
    exact lt_of_lt_of_le (mul_pos hm hvn) hge

lemma hasDerivAt_det_one_add_smul {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    HasDerivAt (fun h : ℝ => (1 + h • X).det) X.trace 0 := by
  have hdet : ∀ h : ℝ, (1 + h • X).det =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, (1 + h • X) (σ i) i := by
    intro h
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp [Units.smul_def, zsmul_eq_mul]
  have hprod_deriv : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ → ℝ) (f' : Fin k → ℝ) (x : ℝ),
      (∀ i ∈ s, HasDerivAt (f i) (f' i) x) →
      HasDerivAt (fun h => ∏ i ∈ s, f i h)
        (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
    intro s f f' x hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const x (1 : ℝ)
    | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hm := h1.mul h2
      have heq : (fun h => ∏ i ∈ insert a s, f i h) =
          (fun h => f a h * ∏ i ∈ s, f i h) := by
        ext h; exact Finset.prod_insert ha
      rw [heq]
      refine hm.congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]; ring
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      HasDerivAt (fun h : ℝ => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, (1 + h • X) (σ i) i)
        (if σ = 1 then X.trace else 0) 0 := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, ↓reduceIte]
      have hprod := hprod_deriv Finset.univ
        (fun i (h : ℝ) => 1 + h * X i i) (fun i => X i i) (0 : ℝ)
        (fun i _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X i i)).const_add 1)
      have heq : (fun h : ℝ => ∏ i : Fin k, (1 + h • X) ((1 : Equiv.Perm (Fin k)) i) i) =
          (fun h : ℝ => ∏ i : Fin k, (1 + h * X i i)) := by
        ext h; refine Finset.prod_congr rfl (fun i _ => by simp)
      rw [heq]
      refine hprod.congr_deriv ?_
      simp [Matrix.trace, Matrix.diag]
    · simp only [hσ, ↓reduceIte]
      have hne1 : ∃ i : Fin k, σ i ≠ i := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨i1, hi1⟩ := hne1
      have hi2 : σ (σ i1) ≠ σ i1 := fun h => hi1 (σ.injective h)
      set i2 := σ i1
      have h12 : i1 ≠ i2 := hi1.symm
      have hrest : HasDerivAt
          (fun h : ℝ => (Equiv.Perm.sign σ : ℝ) *
            ∏ i ∈ (Finset.univ.erase i1).erase i2, (1 + h • X) (σ i) i)
          ((Equiv.Perm.sign σ : ℝ) *
            ∑ i ∈ (Finset.univ.erase i1).erase i2, X (σ i) i *
              ∏ j ∈ ((Finset.univ.erase i1).erase i2).erase i, (1 + (0 : ℝ) • X) (σ j) j) 0 := by
        have hd := hprod_deriv ((Finset.univ.erase i1).erase i2)
          (fun i (h : ℝ) => (1 + h • X) (σ i) i) (fun i => X (σ i) i) (0 : ℝ)
          (fun i _ => by
            have heq_f : (fun h : ℝ => (1 + h • X) (σ i) i) =
                (fun h : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) (σ i) i + h * X (σ i) i) := by
              ext h; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            rw [heq_f]
            exact (((hasDerivAt_id (0 : ℝ)).mul_const (X (σ i) i)).const_add _).congr_deriv (by ring))
        exact hd.const_mul _
      have hfactor : (fun h : ℝ => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, (1 + h • X) (σ i) i) =
          (fun h : ℝ => (h * h) * (X (σ i1) i1 * X (σ i2) i2 *
            ((Equiv.Perm.sign σ : ℝ) *
              ∏ i ∈ (Finset.univ.erase i1).erase i2, (1 + h • X) (σ i) i))) := by
        ext h
        have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
            ← Finset.mul_prod_erase (Finset.univ.erase i1) _ hi2_mem]
        have hi1' : σ i1 ≠ i1 := hi1
        have he1 : (1 + h • X) (σ i1) i1 = h * X (σ i1) i1 := by
          simp only [Matrix.add_apply, Matrix.one_apply, hi1', ↓reduceIte, zero_add,
            Matrix.smul_apply, smul_eq_mul]
        have he2 : (1 + h • X) (σ i2) i2 = h * X (σ i2) i2 := by
          simp only [Matrix.add_apply, Matrix.one_apply, hi2, ↓reduceIte, zero_add,
            Matrix.smul_apply, smul_eq_mul]
        rw [he1, he2]; ring
      rw [hfactor]
      have hh2 : HasDerivAt (fun h : ℝ => h * h) 0 0 := by
        have hm := (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
        exact hm.congr_deriv (by simp)
      have hmul := hh2.mul (hrest.const_mul (X (σ i1) i1 * X (σ i2) i2))
      exact hmul.congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  have heq : (fun h : ℝ => (1 + h • X).det) =
      (fun h : ℝ => ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, (1 + h • X) (σ i) i) := funext hdet
  rw [heq]
  convert hsum using 1
  simp

lemma hasDerivAt_log_det_add_smul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) {u0 : ℝ}
    (hpos : (A + u0 • B).PosDef) :
    HasDerivAt (fun u : ℝ => Real.log (A + u • B).det) ((A + u0 • B)⁻¹ * B).trace u0 := by
  set M := A + u0 • B
  have hunit : IsUnit M.det := hpos.det_pos.ne'.isUnit
  have hfac : ∀ h : ℝ, (A + (u0 + h) • B).det = M.det * (1 + h • (M⁻¹ * B)).det := by
    intro h
    have hm : A + (u0 + h) • B = M * (1 + h • (M⁻¹ * B)) := by
      rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv M hunit, one_mul, add_smul]
      dsimp [M]; abel
    rw [hm, Matrix.det_mul]
  have hd0 : HasDerivAt (fun h : ℝ => (A + (u0 + h) • B).det) (M.det * (M⁻¹ * B).trace) 0 := by
    simp_rw [hfac]
    exact (hasDerivAt_det_one_add_smul (M⁻¹ * B)).const_mul M.det
  have hdu : HasDerivAt (fun u : ℝ => (A + u • B).det) (M.det * (M⁻¹ * B).trace) u0 := by
    have hd0' : HasDerivAt (fun h : ℝ => (A + (u0 + h) • B).det) (M.det * (M⁻¹ * B).trace) (u0 - u0) := by
      rw [sub_self]; exact hd0
    have hsub : HasDerivAt (fun u : ℝ => u - u0) 1 u0 := (hasDerivAt_id u0).sub_const u0
    have hc : HasDerivAt (fun u : ℝ => (A + (u0 + (u - u0)) • B).det)
        ((M.det * (M⁻¹ * B).trace) * 1) u0 :=
      HasDerivAt.comp_of_eq (h := fun u : ℝ => u - u0) u0 hd0 hsub (sub_self u0).symm
    have hfun : (fun u : ℝ => (A + (u0 + (u - u0)) • B).det) =
        (fun u : ℝ => (A + u • B).det) := by
      ext u; simp [add_sub_cancel]
    rw [hfun] at hc
    exact hc.congr_deriv (by ring)
  have hlog := hdu.log hpos.det_pos.ne'
  refine hlog.congr_deriv ?_
  have hMeq : (A + u0 • B).det = M.det := rfl
  rw [hMeq]; field_simp [hpos.det_pos.ne']

lemma inv_quad_ge_of_quad_le {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {M : ℝ} (hM : 0 < M)
    (hle : ∀ w : Fin k → ℝ, star w ⬝ᵥ A.mulVec w ≤ M * (∑ a, w a ^ 2))
    (v : Fin k → ℝ) :
    (∑ a, v a ^ 2) / M ≤ v ⬝ᵥ A⁻¹.mulVec v := by
  set q : ℝ := v ⬝ᵥ A⁻¹.mulVec v
  set nv : ℝ := ∑ a, v a ^ 2
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hsym : A.transpose = A := by
    ext a b; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.isHermitian a) b
  have hsym_inv : A⁻¹.transpose = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  have hinv_A : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  set w : Fin k → ℝ := (1 / M) • v - A⁻¹.mulVec v
  have hpsd_inv : 0 ≤ star w ⬝ᵥ A.mulVec w := hA.posSemidef.dotProduct_mulVec_nonneg w
  have hexp : star w ⬝ᵥ A.mulVec w =
      (1 / M ^ 2) * (star v ⬝ᵥ A.mulVec v) - (2 / M) * nv + q := by
    have hAw : A.mulVec w = (1 / M) • A.mulVec v - v := by
      dsimp [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_A, Matrix.one_mulVec]
    rw [hAw]
    dsimp [w]
    have hdot_sym : (A⁻¹.mulVec v) ⬝ᵥ (A.mulVec v) = nv := by
      have : (A⁻¹.mulVec v) ⬝ᵥ (A.mulVec v) = v ⬝ᵥ ((A⁻¹.transpose * A).mulVec v) := by
        calc (A⁻¹.mulVec v) ⬝ᵥ (A.mulVec v)
            = (v ᵥ* A⁻¹.transpose) ⬝ᵥ (A.mulVec v) := by rw [Matrix.vecMul_transpose]
          _ = v ⬝ᵥ (A⁻¹.transpose.mulVec (A.mulVec v)) := (Matrix.dotProduct_mulVec v A⁻¹.transpose (A.mulVec v)).symm
          _ = v ⬝ᵥ ((A⁻¹.transpose * A).mulVec v) := by rw [Matrix.mulVec_mulVec]
      rw [this, hsym_inv, hA_inv, Matrix.one_mulVec]
      simp [nv, dotProduct, sq]
    simp only [star_trivial, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hdot_sym]
    have hvv : v ⬝ᵥ v = nv := by simp [nv, dotProduct, sq]
    have hcomm : A⁻¹.mulVec v ⬝ᵥ v = v ⬝ᵥ A⁻¹.mulVec v := dotProduct_comm _ _
    rw [hvv, hcomm]
    dsimp [q]; ring
  rw [hexp] at hpsd_inv
  have hAv_le : star v ⬝ᵥ A.mulVec v ≤ M * nv := hle v
  have h1 : (1 / M ^ 2) * (star v ⬝ᵥ A.mulVec v) ≤ nv / M := by
    have := mul_le_mul_of_nonneg_left hAv_le (by positivity : 0 ≤ 1 / M ^ 2)
    calc (1 / M ^ 2) * (star v ⬝ᵥ A.mulVec v) ≤ (1 / M ^ 2) * (M * nv) := this
      _ = nv / M := by field_simp [hM.ne']
  have h2 : (2 / M) * nv = 2 * (nv / M) := by ring
  linarith

lemma inv_quad_le_of_quad_ge {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {m : ℝ} (hm : 0 < m)
    (hge : ∀ w : Fin k → ℝ, m * (∑ a, w a ^ 2) ≤ star w ⬝ᵥ A.mulVec w)
    (v : Fin k → ℝ) :
    v ⬝ᵥ A⁻¹.mulVec v ≤ (∑ a, v a ^ 2) / m := by
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hinv_A : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  set u : Fin k → ℝ := A⁻¹.mulVec v
  have hAu : A.mulVec u = v := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, hinv_A, Matrix.one_mulVec]
  have h1 : m * (∑ a, u a ^ 2) ≤ u ⬝ᵥ v := by
    have := hge u; rw [hAu] at this; simpa [star_trivial] using this
  have h2 : (u ⬝ᵥ v) ^ 2 ≤ (∑ a, u a ^ 2) * (∑ a, v a ^ 2) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hq_nonneg : 0 ≤ u ⬝ᵥ v := le_trans (mul_nonneg hm.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) h1
  have hq_eq : v ⬝ᵥ A⁻¹.mulVec v = u ⬝ᵥ v := by
    rw [dotProduct_comm]
  rw [hq_eq]
  by_cases h0 : u ⬝ᵥ v = 0
  · rw [h0]; exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hm.le
  · have hq_pos : 0 < u ⬝ᵥ v := lt_of_le_of_ne hq_nonneg (Ne.symm h0)
    have hmul : m * (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ v) * (∑ a, v a ^ 2) := by
      calc m * (u ⬝ᵥ v) ^ 2 ≤ m * ((∑ a, u a ^ 2) * (∑ a, v a ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hm.le
        _ = (m * (∑ a, u a ^ 2)) * (∑ a, v a ^ 2) := by ring
        _ ≤ (u ⬝ᵥ v) * (∑ a, v a ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hcancel : m * (u ⬝ᵥ v) ≤ ∑ a, v a ^ 2 := by nlinarith
    exact (le_div_iff₀ hm).mpr (by linarith)

lemma trace_mul_vecMulVec {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    (M * vecMulVec v v).trace = v ⬝ᵥ M.mulVec v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma phiDet_levelset_max_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (S : Finset (Fin n)) {t M : ℝ} (ht : 0 < t) (htM : t ≤ M)
    (hS : ∀ i ∈ S, s i = M) (hrest : ∀ i ∉ S, s i ≤ t) :
    phiDet c u (fun i => if i ∈ S then t else s i) ≤ phiDet c u s := by
  let sAt : ℝ → Fin n → ℝ := fun r i => if i ∈ S then r else s i
  let A : Matrix (Fin k) (Fin k) ℝ := ∑ i ∈ Sᶜ, (c i * s i) • vecMulVec (u i) (u i)
  let B : Matrix (Fin k) (Fin k) ℝ := ∑ j ∈ S, c j • vecMulVec (u j) (u j)
  have hM_eq : ∀ r : ℝ, frameMat c u (sAt r) = A + r • B := by
    intro r
    unfold frameMat
    rw [← Finset.sum_compl_add_sum S]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [sAt, Finset.mem_compl.mp hi]
    · simp only [B, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp [sAt, hj, mul_comm]
  have hsAt_pos : ∀ r ∈ Set.Icc t M, ∀ i, 0 < sAt r i := by
    intro r hr i; dsimp [sAt]
    by_cases hi : i ∈ S
    · simp [hi]; linarith [hr.1]
    · simp [hi, hs i]
  have hsAt_le : ∀ r ∈ Set.Icc t M, ∀ i, sAt r i ≤ r := by
    intro r hr i; dsimp [sAt]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]; linarith [hrest i hi, hr.1]
  have hsum_eq : ∀ r : ℝ, ∑ i, c i * Real.log (sAt r i) =
      (∑ i ∈ Sᶜ, c i * Real.log (s i)) + (∑ j ∈ S, c j) * Real.log r := by
    intro r
    rw [← Finset.sum_compl_add_sum S]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by simp [sAt, Finset.mem_compl.mp hi])
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by simp [sAt, hj])
  let g : ℝ → ℝ := fun r => phiDet c u (sAt r)
  have hg_deriv : ∀ r ∈ Set.Icc t M,
      HasDerivAt g (((frameMat c u (sAt r))⁻¹ * B).trace - (∑ j ∈ S, c j) / r) r := by
    intro r hr
    have hrp : 0 < r := lt_of_lt_of_le ht hr.1
    have hpd : (A + r • B).PosDef := by
      rw [← hM_eq r]; exact frameMat_posDef hP (hsAt_pos r hr)
    have hd1 : HasDerivAt (fun x => Real.log (frameMat c u (sAt x)).det)
        (((frameMat c u (sAt r))⁻¹ * B).trace) r := by
      simp_rw [hM_eq]; exact hasDerivAt_log_det_add_smul A B hpd
    have hd2 : HasDerivAt (fun x => ∑ i, c i * Real.log (sAt x i)) ((∑ j ∈ S, c j) / r) r := by
      simp_rw [hsum_eq]
      have hlog := (Real.hasDerivAt_log hrp.ne').const_mul (∑ j ∈ S, c j)
      convert hlog.const_add (∑ i ∈ Sᶜ, c i * Real.log (s i)) using 1
      ring
    exact hd1.sub hd2
  have hg_nonneg : ∀ r ∈ Set.Icc t M,
      0 ≤ ((frameMat c u (sAt r))⁻¹ * B).trace - (∑ j ∈ S, c j) / r := by
    intro r hr
    have hrp : 0 < r := lt_of_lt_of_le ht hr.1
    have hpd : (frameMat c u (sAt r)).PosDef := frameMat_posDef hP (hsAt_pos r hr)
    have htr : ((frameMat c u (sAt r))⁻¹ * B).trace =
        ∑ j ∈ S, c j * (u j ⬝ᵥ (frameMat c u (sAt r))⁻¹.mulVec (u j)) := by
      simp only [B, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, trace_mul_vecMulVec]
    rw [htr, div_eq_mul_inv, Finset.sum_mul]
    have hge : ∑ j ∈ S, c j * r⁻¹ ≤
        ∑ j ∈ S, c j * (u j ⬝ᵥ (frameMat c u (sAt r))⁻¹.mulVec (u j)) := by
      apply Finset.sum_le_sum
      intro j _
      have hq := inv_quad_ge_of_quad_le hpd hrp (frameMat_quad_le hP (hsAt_le r hr)) (u j)
      rw [hP.u_norm_sq j] at hq
      have := mul_le_mul_of_nonneg_left hq (hP.c_nonneg j)
      simpa [div_eq_mul_inv] using this
    linarith
  have hmono : MonotoneOn g (Set.Icc t M) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t M)
      (fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hg_deriv r (interior_subset hr)).deriv]; exact hg_nonneg r (interior_subset hr))
  have hs_eq : sAt M = s := by
    ext i; dsimp [sAt]; by_cases hi : i ∈ S <;> simp [hi, hS]
  have hle := hmono ⟨le_rfl, htM⟩ ⟨htM, le_rfl⟩ htM
  simpa [g, sAt, hs_eq] using hle

lemma phiDet_levelset_min_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (S : Finset (Fin n)) {m t : ℝ} (hm : 0 < m) (hmt : m ≤ t)
    (hS : ∀ i ∈ S, s i = m) (hrest : ∀ i ∉ S, t ≤ s i) :
    phiDet c u (fun i => if i ∈ S then t else s i) ≤ phiDet c u s := by
  let sAt : ℝ → Fin n → ℝ := fun r i => if i ∈ S then r else s i
  let A : Matrix (Fin k) (Fin k) ℝ := ∑ i ∈ Sᶜ, (c i * s i) • vecMulVec (u i) (u i)
  let B : Matrix (Fin k) (Fin k) ℝ := ∑ j ∈ S, c j • vecMulVec (u j) (u j)
  have hM_eq : ∀ r : ℝ, frameMat c u (sAt r) = A + r • B := by
    intro r
    unfold frameMat
    rw [← Finset.sum_compl_add_sum S]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [sAt, Finset.mem_compl.mp hi]
    · simp only [B, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp [sAt, hj, mul_comm]
  have hsAt_pos : ∀ r ∈ Set.Icc m t, ∀ i, 0 < sAt r i := by
    intro r hr i; dsimp [sAt]
    by_cases hi : i ∈ S
    · simp [hi]; linarith [hr.1]
    · simp [hi, hs i]
  have hsAt_ge : ∀ r ∈ Set.Icc m t, ∀ i, r ≤ sAt r i := by
    intro r hr i; dsimp [sAt]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]; linarith [hrest i hi, hr.2]
  have hsum_eq : ∀ r : ℝ, ∑ i, c i * Real.log (sAt r i) =
      (∑ i ∈ Sᶜ, c i * Real.log (s i)) + (∑ j ∈ S, c j) * Real.log r := by
    intro r
    rw [← Finset.sum_compl_add_sum S]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by simp [sAt, Finset.mem_compl.mp hi])
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by simp [sAt, hj])
  let g : ℝ → ℝ := fun r => phiDet c u (sAt r)
  have hg_deriv : ∀ r ∈ Set.Icc m t,
      HasDerivAt g (((frameMat c u (sAt r))⁻¹ * B).trace - (∑ j ∈ S, c j) / r) r := by
    intro r hr
    have hrp : 0 < r := lt_of_lt_of_le hm hr.1
    have hpd : (A + r • B).PosDef := by
      rw [← hM_eq r]; exact frameMat_posDef hP (hsAt_pos r hr)
    have hd1 : HasDerivAt (fun x => Real.log (frameMat c u (sAt x)).det)
        (((frameMat c u (sAt r))⁻¹ * B).trace) r := by
      simp_rw [hM_eq]; exact hasDerivAt_log_det_add_smul A B hpd
    have hd2 : HasDerivAt (fun x => ∑ i, c i * Real.log (sAt x i)) ((∑ j ∈ S, c j) / r) r := by
      simp_rw [hsum_eq]
      have hlog := (Real.hasDerivAt_log hrp.ne').const_mul (∑ j ∈ S, c j)
      convert hlog.const_add (∑ i ∈ Sᶜ, c i * Real.log (s i)) using 1
      ring
    exact hd1.sub hd2
  have hg_nonpos : ∀ r ∈ Set.Icc m t,
      ((frameMat c u (sAt r))⁻¹ * B).trace - (∑ j ∈ S, c j) / r ≤ 0 := by
    intro r hr
    have hrp : 0 < r := lt_of_lt_of_le hm hr.1
    have hpd : (frameMat c u (sAt r)).PosDef := frameMat_posDef hP (hsAt_pos r hr)
    have htr : ((frameMat c u (sAt r))⁻¹ * B).trace =
        ∑ j ∈ S, c j * (u j ⬝ᵥ (frameMat c u (sAt r))⁻¹.mulVec (u j)) := by
      simp only [B, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, trace_mul_vecMulVec]
    rw [htr, div_eq_mul_inv, Finset.sum_mul]
    have hle : ∑ j ∈ S, c j * (u j ⬝ᵥ (frameMat c u (sAt r))⁻¹.mulVec (u j)) ≤
        ∑ j ∈ S, c j * r⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      have hq := inv_quad_le_of_quad_ge hpd hrp (frameMat_quad_ge hP (hsAt_ge r hr)) (u j)
      rw [hP.u_norm_sq j] at hq
      have := mul_le_mul_of_nonneg_left hq (hP.c_nonneg j)
      simpa [div_eq_mul_inv] using this
    linarith
  have hanti : AntitoneOn g (Set.Icc m t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc m t)
      (fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [(hg_deriv r (interior_subset hr)).deriv]; exact hg_nonpos r (interior_subset hr))
  have hs_eq : sAt m = s := by
    ext i; dsimp [sAt]; by_cases hi : i ∈ S <;> simp [hi, hS]
  have hle := hanti ⟨le_rfl, hmt⟩ ⟨hmt, le_rfl⟩ hmt
  simpa [g, sAt, hs_eq] using hle

theorem phiDet_min_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {B : ℝ} (hB : 0 < B) :
    ∀ {s : Fin n → ℝ}, (∀ i, 0 < s i) → phiDet c u (fun i => min (s i) B) ≤ phiDet c u s := by
  suffices h : ∀ d : ℕ, ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
      ((Finset.univ.filter (fun i => B < s i)).image s).card ≤ d →
      phiDet c u (fun i => min (s i) B) ≤ phiDet c u s by
    intro s hs; exact h _ s hs le_rfl
  intro d
  induction d with
  | zero =>
    intro s _ hcard
    have hle : ∀ i, s i ≤ B := by
      intro i; by_contra hgt; push Not at hgt
      have : s i ∈ (Finset.univ.filter (fun i => B < s i)).image s :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩, rfl⟩
      have := Finset.card_pos.mpr ⟨s i, this⟩; omega
    have heq : (fun i => min (s i) B) = s := funext (fun i => min_eq_left (hle i))
    rw [heq]
  | succ d ih =>
    intro s hs hcard
    set bad := Finset.univ.filter (fun i => B < s i)
    set vals := bad.image s
    by_cases hvals_ne : vals.Nonempty
    · set M := vals.max' hvals_ne
      have hM_mem : M ∈ vals := Finset.max'_mem vals hvals_ne
      have hM_gt : B < M := by
        rcases Finset.mem_image.mp hM_mem with ⟨i, hi, heq⟩
        rw [← heq]; exact (Finset.mem_filter.mp hi).2
      set S := Finset.univ.filter (fun i => s i = M)
      set rest_vals := vals.erase M
      set t : ℝ := if h : rest_vals.Nonempty then rest_vals.max' h else B
      have ht_ge : B ≤ t := by
        dsimp [t]; split_ifs with h
        · have hmem := Finset.max'_mem rest_vals h
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hmem) with ⟨i, hi, heq⟩
          rw [← heq]; exact ((Finset.mem_filter.mp hi).2).le
        · exact le_rfl
      have ht_le_M : t ≤ M := by
        dsimp [t]; split_ifs with h
        · exact Finset.le_max' vals _ (Finset.mem_of_mem_erase (Finset.max'_mem rest_vals h))
        · exact hM_gt.le
      have hS_eq : ∀ i ∈ S, s i = M := fun i hi => (Finset.mem_filter.mp hi).2
      have hrest_le : ∀ i ∉ S, s i ≤ t := by
        intro i hi
        have hneM : s i ≠ M := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        by_cases hgt : B < s i
        · have hmem : s i ∈ rest_vals := Finset.mem_erase.mpr
            ⟨hneM, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩, rfl⟩⟩
          have hne : rest_vals.Nonempty := ⟨s i, hmem⟩
          dsimp [t]; rw [dite_eq_left hne]
          exact Finset.le_max' rest_vals (s i) hmem
        · linarith
      set s' : Fin n → ℝ := fun i => if i ∈ S then t else s i
      have ht_pos : 0 < t := lt_of_lt_of_le hB ht_ge
      have hs'_pos : ∀ i, 0 < s' i := fun i => by dsimp [s']; split_ifs <;> [exact ht_pos; exact hs i]
      have hstep : phiDet c u s' ≤ phiDet c u s :=
        phiDet_levelset_max_le hP hs S ht_pos ht_le_M hS_eq hrest_le
      have himg_sub : (Finset.univ.filter (fun i => B < s' i)).image s' ⊆ rest_vals := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        have hgt : B < s' i := (Finset.mem_filter.mp hi).2
        dsimp [s'] at hgt ⊢
        by_cases hS_i : i ∈ S
        · simp only [hS_i, ↓reduceIte] at hgt ⊢
          dsimp [t] at hgt ⊢
          by_cases hne : rest_vals.Nonempty
          · simp [hne, Finset.max'_mem rest_vals hne]
          · simp [hne] at hgt
        · simp only [hS_i, ↓reduceIte] at hgt ⊢
          have hneM : s i ≠ M := fun h => hS_i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact Finset.mem_erase.mpr
            ⟨hneM, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩, rfl⟩⟩
      have hcard_le : ((Finset.univ.filter (fun i => B < s' i)).image s').card ≤ d := by
        have h1 := Finset.card_le_card himg_sub
        have h2 : rest_vals.card = vals.card - 1 := Finset.card_erase_of_mem hM_mem
        have h3 : 0 < vals.card := Finset.card_pos.mpr hvals_ne
        omega
      have hmin_eq : (fun i => min (s' i) B) = (fun i => min (s i) B) := by
        ext i; dsimp [s']
        by_cases hS_i : i ∈ S
        · simp [hS_i, hS_eq i hS_i, min_eq_right ht_ge, min_eq_right hM_gt.le]
        · simp [hS_i]
      calc phiDet c u (fun i => min (s i) B)
          = phiDet c u (fun i => min (s' i) B) := by rw [hmin_eq]
        _ ≤ phiDet c u s' := ih s' hs'_pos hcard_le
        _ ≤ phiDet c u s := hstep
    · have h0 : ((Finset.univ.filter (fun i => B < s i)).image s).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hvals_ne)
      exact ih s hs (by omega)

theorem phiDet_max_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {A : ℝ} (_hA : 0 < A) :
    ∀ {s : Fin n → ℝ}, (∀ i, 0 < s i) → phiDet c u (fun i => max (s i) A) ≤ phiDet c u s := by
  suffices h : ∀ d : ℕ, ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
      ((Finset.univ.filter (fun i => s i < A)).image s).card ≤ d →
      phiDet c u (fun i => max (s i) A) ≤ phiDet c u s by
    intro s hs; exact h _ s hs le_rfl
  intro d
  induction d with
  | zero =>
    intro s _ hcard
    have hge : ∀ i, A ≤ s i := by
      intro i; by_contra hlt; push Not at hlt
      have : s i ∈ (Finset.univ.filter (fun i => s i < A)).image s :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩
      have := Finset.card_pos.mpr ⟨s i, this⟩; omega
    have heq : (fun i => max (s i) A) = s := funext (fun i => max_eq_left (hge i))
    rw [heq]
  | succ d ih =>
    intro s hs hcard
    set bad := Finset.univ.filter (fun i => s i < A)
    set vals := bad.image s
    by_cases hne : vals.Nonempty
    · set m := vals.min' hne
      have hm_mem : m ∈ vals := Finset.min'_mem vals hne
      have hm_lt : m < A := by
        rcases Finset.mem_image.mp hm_mem with ⟨i, hi, heq⟩
        rw [← heq]; exact (Finset.mem_filter.mp hi).2
      have hm_pos : 0 < m := by
        rcases Finset.mem_image.mp hm_mem with ⟨i, _, heq⟩; rw [← heq]; exact hs i
      set S := Finset.univ.filter (fun i => s i = m)
      set rest_vals := vals.erase m
      set t : ℝ := if h : rest_vals.Nonempty then rest_vals.min' h else A
      have ht_le : t ≤ A := by
        dsimp [t]; split_ifs with h
        · rcases Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.min'_mem rest_vals h)) with ⟨i, hi, heq⟩
          rw [← heq]; exact ((Finset.mem_filter.mp hi).2).le
        · exact le_rfl
      have hm_le_t : m ≤ t := by
        dsimp [t]; split_ifs with h
        · exact Finset.min'_le vals _ (Finset.mem_of_mem_erase (Finset.min'_mem rest_vals h))
        · exact hm_lt.le
      have hS_eq : ∀ i ∈ S, s i = m := fun i hi => (Finset.mem_filter.mp hi).2
      have hrest_ge : ∀ i ∉ S, t ≤ s i := by
        intro i hi
        have hnem : s i ≠ m := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        by_cases hlt : s i < A
        · have hmem : s i ∈ rest_vals := Finset.mem_erase.mpr
            ⟨hnem, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩⟩
          have hrn : rest_vals.Nonempty := ⟨s i, hmem⟩
          dsimp [t]; rw [dite_eq_left hrn]
          exact Finset.min'_le rest_vals (s i) hmem
        · linarith
      set s' : Fin n → ℝ := fun i => if i ∈ S then t else s i
      have ht_pos : 0 < t := lt_of_lt_of_le hm_pos hm_le_t
      have hs'_pos : ∀ i, 0 < s' i := fun i => by dsimp [s']; split_ifs <;> [exact ht_pos; exact hs i]
      have hstep : phiDet c u s' ≤ phiDet c u s :=
        phiDet_levelset_min_le hP hs S hm_pos hm_le_t hS_eq hrest_ge
      have himg_sub : (Finset.univ.filter (fun i => s' i < A)).image s' ⊆ rest_vals := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        have hlt : s' i < A := (Finset.mem_filter.mp hi).2
        dsimp [s'] at hlt ⊢
        by_cases hS_i : i ∈ S
        · simp only [hS_i, ↓reduceIte] at hlt ⊢
          dsimp [t] at hlt ⊢
          by_cases hrn : rest_vals.Nonempty
          · simp [hrn, Finset.min'_mem rest_vals hrn]
          · simp [hrn] at hlt
        · simp only [hS_i, ↓reduceIte] at hlt ⊢
          have hnem : s i ≠ m := fun h => hS_i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact Finset.mem_erase.mpr
            ⟨hnem, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩⟩
      have hcard_le : ((Finset.univ.filter (fun i => s' i < A)).image s').card ≤ d := by
        have h1 := Finset.card_le_card himg_sub
        have h2 : rest_vals.card = vals.card - 1 := Finset.card_erase_of_mem hm_mem
        have h3 : 0 < vals.card := Finset.card_pos.mpr hne
        omega
      have hmax_eq : (fun i => max (s' i) A) = (fun i => max (s i) A) := by
        ext i; dsimp [s']
        by_cases hS_i : i ∈ S
        · simp [hS_i, hS_eq i hS_i, max_eq_right ht_le, max_eq_right hm_lt.le]
        · simp [hS_i]
      calc phiDet c u (fun i => max (s i) A)
          = phiDet c u (fun i => max (s' i) A) := by rw [hmax_eq]
        _ ≤ phiDet c u s' := ih s' hs'_pos hcard_le
        _ ≤ phiDet c u s := hstep
    · have h0 : ((Finset.univ.filter (fun i => s i < A)).image s).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      exact ih s hs (by omega)

theorem phiDet_clamp_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    phiDet c u (fun i => min (max (s i) A) B) ≤ phiDet c u s := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hmax_pos : ∀ i, 0 < max (s i) A := fun i => lt_of_lt_of_le hA (le_max_right _ _)
  exact le_trans (phiDet_min_le hP hB hmax_pos) (phiDet_max_le hP hA hs)

end ReverseBrunnMinkowskiLB
