module

public import ReverseBrunnMinkowskiLB.Szasz
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity


open scoped BigOperators Matrix
open Matrix Finset

public section

namespace ReverseBrunnMinkowskiLB

@[expose] noncomputable def minorDet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det

lemma minorDet_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (S : Finset (Fin n)) :
    0 < minorDet A S :=
  (hA.submatrix Subtype.val_injective).det_pos

theorem det_le_det_add_smul_vecMulVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (v : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    S.det ≤ (S + t • Matrix.vecMulVec v v).det := by
  have hS_inv : S⁻¹.PosDef := hS.inv
  have hdet_pos : 0 < S.det := hS.det_pos
  have hfac : S + t • Matrix.vecMulVec v v = S * (1 + t • Matrix.vecMulVec (S⁻¹.mulVec v) v) := by
    have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have : ∑ k : Fin n, S i k * (S⁻¹.mulVec v k * v j) =
        ((S * S⁻¹).mulVec v) i * v j := by
      simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
    rw [this, hmul, Matrix.one_mulVec]
  rw [hfac, Matrix.det_mul]
  have hsyl : (1 + t • Matrix.vecMulVec (S⁻¹.mulVec v) v).det = 1 + t * (v ⬝ᵥ S⁻¹.mulVec v) := by
    let u : Fin n → ℝ := fun i => t * S⁻¹.mulVec v i
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
      Fin.cases (Fin.cases (1 : ℝ) (fun b => -v b) j)
                (fun a => Fin.cases (u a) (fun b => (1 : Matrix (Fin n) (Fin n) ℝ) a b) j) i
    let L1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
      Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j)
                (fun a => Fin.cases (-u a) (fun b => (1 : Matrix (Fin n) (Fin n) ℝ) a b) j) i
    let L2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
      Fin.cases (Fin.cases (1 : ℝ) (fun b => v b) j)
                (fun a => Fin.cases (0 : ℝ) (fun b => (1 : Matrix (Fin n) (Fin n) ℝ) a b) j) i
    have hL1_det : L1.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h0 : L1 0 0 = 1 := by simp [L1]
      have hr : ∀ x : Fin n, L1 0 x.succ = 0 := fun x => by simp [L1]
      have hs : L1.submatrix Fin.succ Fin.succ = 1 := by
        ext i j; change L1 i.succ j.succ = _; simp [L1]
      simp only [h0, hr, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs, Matrix.det_one]
    have hL2_det : L2.det = 1 := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have h0 : L2 0 0 = 1 := by simp [L2]
      have hc : ∀ x : Fin n, L2 x.succ 0 = 0 := fun x => by simp [L2]
      have hs : L2.submatrix Fin.succ Fin.succ = 1 := by
        ext i j; change L2 i.succ j.succ = _; simp [L2]
      simp only [h0, hc, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs, Matrix.det_one]
    have h1 : (L1 * M).det = (1 + t • Matrix.vecMulVec (S⁻¹.mulVec v) v).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have h00 : (L1 * M) 0 0 = 1 := by
        change ∑ k : Fin (n + 1), L1 0 k * M k 0 = 1
        rw [Fin.sum_univ_succ]; simp [L1, M]
      have hcol : ∀ i : Fin n, (L1 * M) i.succ 0 = 0 := fun i => by
        change ∑ k : Fin (n + 1), L1 i.succ k * M k 0 = 0
        rw [Fin.sum_univ_succ]; simp [L1, M, Matrix.one_apply]
      have hsub : (L1 * M).submatrix Fin.succ Fin.succ = 1 + t • Matrix.vecMulVec (S⁻¹.mulVec v) v := by
        ext i j
        change ∑ k : Fin (n + 1), L1 i.succ k * M k j.succ = _
        rw [Fin.sum_univ_succ]
        simp [L1, M, u, Matrix.vecMulVec_apply, Matrix.one_apply]; ring
      simp only [h00, hcol, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hsub]
    have h2 : (L2 * M).det = 1 + t * (v ⬝ᵥ S⁻¹.mulVec v) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h00 : (L2 * M) 0 0 = 1 + t * (v ⬝ᵥ S⁻¹.mulVec v) := by
        change ∑ k : Fin (n + 1), L2 0 k * M k 0 = _
        rw [Fin.sum_univ_succ]
        simp only [L2, M, u, Fin.cases_zero, Fin.cases_succ, one_mul, dotProduct, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun k _ => by ring)
      have hrow : ∀ j : Fin n, (L2 * M) 0 j.succ = 0 := fun j => by
        change ∑ k : Fin (n + 1), L2 0 k * M k j.succ = 0
        rw [Fin.sum_univ_succ]; simp [L2, M, Matrix.one_apply]
      have hsub : (L2 * M).submatrix Fin.succ Fin.succ = 1 := by
        ext i j
        change ∑ k : Fin (n + 1), L2 i.succ k * M k j.succ = _
        rw [Fin.sum_univ_succ]; simp [L2, M, Matrix.one_apply]
      simp only [h00, hrow, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hsub, Matrix.det_one, mul_one]
    have hm1 : (L1 * M).det = M.det := by simp [Matrix.det_mul, hL1_det]
    have hm2 : (L2 * M).det = M.det := by simp [Matrix.det_mul, hL2_det]
    rw [← h1, hm1, ← hm2, h2]
  rw [hsyl]
  have hquad_nn : 0 ≤ v ⬝ᵥ S⁻¹.mulVec v := by
    by_cases hv : v = 0
    · subst hv; simp
    · have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hS_inv).2 hv
      simpa [star_trivial] using h.le
  have hmul_nn : 0 ≤ t * (v ⬝ᵥ S⁻¹.mulVec v) := mul_nonneg ht hquad_nn
  nlinarith

lemma minorDet_insert_zero {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) (T : Finset (Fin n)) :
    let d := A 0 0
    let v : Fin n → ℝ := fun i => A 0 i.succ
    let S : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ - d⁻¹ • Matrix.vecMulVec v v
    minorDet A (insert 0 (T.image Fin.succ)) = d * minorDet S T := by
  intro d v S
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f : Fin (T.card + 1) → Fin (n + 1) := Fin.cons 0 (fun i => (e i).val.succ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => simp [f, (Fin.succ_ne_zero _).symm] at hab
    | succ i =>
      cases b using Fin.cases with
      | zero => simp [f, Fin.succ_ne_zero] at hab
      | succ j =>
        simp only [f, Fin.cons_succ, Fin.succ_inj] at hab
        have := e.injective (Subtype.ext hab)
        exact congrArg Fin.succ this
  have hrange : Set.range f = (insert 0 (T.image Fin.succ) : Finset (Fin (n + 1))) := by
    ext x; constructor
    · rintro ⟨a, rfl⟩
      cases a using Fin.cases with
      | zero => simp [f]
      | succ i =>
        simp only [f, Fin.cons_succ, Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
        right; exact ⟨(e i).val, (e i).property, rfl⟩
    · intro hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact ⟨0, by simp [f]⟩
      · exact ⟨(e.symm ⟨y, hy⟩).succ, by simp [f]⟩
  let eqv : Fin (T.card + 1) ≃ ↥(insert (0 : Fin (n + 1)) (T.image Fin.succ)) :=
    Equiv.ofBijective (fun i => ⟨f i, by
      have : f i ∈ Set.range f := ⟨i, rfl⟩
      rwa [hrange] at this⟩)
      ⟨fun a b h => hf_inj (by exact congrArg (Subtype.val : ↥(insert (0 : Fin (n + 1)) (T.image Fin.succ)) → Fin (n + 1)) h),
       fun ⟨y, hy⟩ => by
        have : y ∈ Set.range f := by rwa [hrange]
        obtain ⟨a, ha⟩ := this
        exact ⟨a, Subtype.ext ha⟩⟩
  have hdet_eq : minorDet A (insert 0 (T.image Fin.succ)) = (A.submatrix f f).det := by
    unfold minorDet
    have hfe : f ∘ eqv.symm = Subtype.val := by
      funext x
      have h := eqv.apply_symm_apply x
      exact congrArg Subtype.val h
    have := Matrix.det_reindex_self eqv (A.submatrix f f)
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix, hfe] using this
  rw [hdet_eq]
  obtain ⟨_, _, hschur⟩ := schur_det_fin_succ (hA.submatrix hf_inj)
  have hsub_eq :
      (A.submatrix f f).submatrix Fin.succ Fin.succ -
        ((A.submatrix f f) 0 0)⁻¹ • Matrix.vecMulVec (fun i => (A.submatrix f f) 0 i.succ)
          (fun i => (A.submatrix f f) 0 i.succ) =
      S.submatrix (fun i => (e i).val) (fun i => (e i).val) := by
    ext i j; simp [S, f, d, v, Matrix.vecMulVec_apply]
  rw [hschur, hsub_eq]
  have h00 : (A.submatrix f f) 0 0 = d := by simp [f, d]
  rw [h00]; congr 1
  unfold minorDet
  have he_inv : (fun i => (e i).val) ∘ e.symm = Subtype.val := by
    funext x; exact congrArg Subtype.val (e.apply_symm_apply x)
  have := Matrix.det_reindex_self e (S.submatrix (fun i : Fin T.card => (e i).val) (fun i : Fin T.card => (e i).val))
  simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix, he_inv] using this.symm

theorem szasz_ineq :
    ∀ (n m : ℕ), 1 ≤ m → m ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
        A.det ^ Nat.choose (n - 1) (m - 1) ≤
          ∏ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, minorDet A S
  | 0, _, hm, hmn, _, _ => by omega
  | n + 1, m, hm, hmn, A, hA => by
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.sub_self, Nat.choose_zero_right, pow_one]
      have hprod_eq : ∏ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 1, minorDet A S =
          ∏ i : Fin (n + 1), A i i := by
        refine Finset.prod_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS₁).2).choose_spec
          have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS₂).2).choose_spec
          rw [h1, h2, heq]
        · intro i _
          refine ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩, ?_⟩
          have h := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
          exact (Finset.singleton_injective h).symm
        · intro S hS
          set i := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose
          have hi : S = {i} := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2).choose_spec
          rw [hi]; unfold minorDet
          let eqv : Fin 1 ≃ ({i} : Finset (Fin (n + 1))) :=
            ⟨fun _ => ⟨i, Finset.mem_singleton_self i⟩, fun _ => 0,
             fun a => Fin.ext (by omega), fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm⟩
          have h := Matrix.det_reindex_self eqv (A.submatrix (fun a : Fin 1 => (eqv a).val) (fun a : Fin 1 => (eqv a).val))
          simp
      rw [hprod_eq]; exact hadamard_det_le_prod_diag hA
    · by_cases hmn_eq : m = n + 1
      · subst hmn_eq
        simp only [Nat.add_sub_cancel, Nat.choose_self, pow_one]
        have hpc : (Finset.univ : Finset (Fin (n + 1))).powersetCard (n + 1) = {Finset.univ} := by
          ext S; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
          constructor
          · intro ⟨_, hcard⟩; exact Finset.eq_univ_of_card S (by simpa using hcard)
          · rintro rfl; exact ⟨Finset.subset_univ _, by simp⟩
        rw [hpc, Finset.prod_singleton]; unfold minorDet
        let eqv : Fin (n + 1) ≃ (Finset.univ : Finset (Fin (n + 1))) :=
          ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun x => x.val, fun _ => rfl, fun _ => rfl⟩
        have h := Matrix.det_reindex_self eqv.symm (A.submatrix (fun x : Finset.univ => x.val) (fun x : Finset.univ => x.val))
        have hid : A.submatrix ((fun x : Finset.univ => x.val) ∘ fun i => (⟨i, Finset.mem_univ i⟩ : Finset.univ))
            ((fun x : Finset.univ => x.val) ∘ fun i => (⟨i, Finset.mem_univ i⟩ : Finset.univ)) = A := by
          ext i j; rfl
        rw [Matrix.reindex_apply, Matrix.submatrix_submatrix] at h
        change (A.submatrix _ _).det = _ at h
        exact (by rw [← hid]; exact h.le)
      ·
        have hm2 : 2 ≤ m := by omega
        have hmlt : m ≤ n := by omega
        obtain ⟨hd, hS, hdet⟩ := schur_det_fin_succ hA
        set d := A 0 0
        set v : Fin n → ℝ := fun i => A 0 i.succ
        set B : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
        set S : Matrix (Fin n) (Fin n) ℝ := B - d⁻¹ • Matrix.vecMulVec v v
        have ih1 := szasz_ineq n (m - 1) (by omega) (by omega) S hS
        have ih2 := szasz_ineq n m (by omega) hmlt S hS
        let P_in := ((Finset.univ : Finset (Fin (n + 1))).powersetCard m).filter (fun T => (0 : Fin (n + 1)) ∈ T)
        let P_out := ((Finset.univ : Finset (Fin (n + 1))).powersetCard m).filter (fun T => (0 : Fin (n + 1)) ∉ T)
        have hpart : ∏ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard m, minorDet A T =
            (∏ T ∈ P_in, minorDet A T) * (∏ T ∈ P_out, minorDet A T) := by
          exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
        have hpin : ∏ T ∈ P_in, minorDet A T =
            d ^ Nat.choose n (m - 1) *
              ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1), minorDet S U := by
          have hbij : ∏ T ∈ P_in, minorDet A T =
              ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1),
                (d * minorDet S U) := by
            refine (Finset.prod_bij (fun U _ => insert 0 (U.image Fin.succ)) ?_ ?_ ?_ ?_).symm
            · intro U hU
              have hcard := (Finset.mem_powersetCard.mp hU).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.mem_insert_self _ _⟩
              have hnot0 : (0 : Fin (n + 1)) ∉ U.image Fin.succ := by
                simp [Fin.succ_ne_zero]
              rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (Fin.succ_injective n), hcard]
              omega
            · intro U₁ _ U₂ _ heq
              ext x
              have := Finset.ext_iff.mp heq x.succ
              simpa [Fin.succ_ne_zero, Fin.succ_inj] using this
            · intro T hT
              obtain ⟨hTp, h0T⟩ := Finset.mem_filter.mp hT
              have hcard := (Finset.mem_powersetCard.mp hTp).2
              let U : Finset (Fin n) := Finset.univ.filter (fun x => x.succ ∈ T)
              refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
              · have hTeq : T = insert 0 (U.image Fin.succ) := by
                  ext z; cases z using Fin.cases with
                  | zero => simp [h0T]
                  | succ x => simp [U, Fin.succ_ne_zero, Fin.succ_inj]
                have hnot0 : (0 : Fin (n + 1)) ∉ U.image Fin.succ := by simp [Fin.succ_ne_zero]
                rw [hTeq, Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (Fin.succ_injective n)] at hcard
                omega
              · ext z; cases z using Fin.cases with
                | zero => simp [h0T]
                | succ x => simp [U, Fin.succ_ne_zero, Fin.succ_inj]
            · intro U _; exact (minorDet_insert_zero hA U).symm
          rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have hpout : ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, minorDet S U ≤
            ∏ T ∈ P_out, minorDet A T := by
          have hbij : ∏ T ∈ P_out, minorDet A T =
              ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, minorDet B U := by
            refine (Finset.prod_bij (fun U _ => U.image Fin.succ) ?_ ?_ ?_ ?_).symm
            · intro U hU
              have hcard := (Finset.mem_powersetCard.mp hU).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp [Fin.succ_ne_zero]⟩
              rw [Finset.card_image_of_injective _ (Fin.succ_injective n), hcard]
            · intro U₁ _ U₂ _ heq
              ext x; have := Finset.ext_iff.mp heq x.succ
              simpa [Fin.succ_inj] using this
            · intro T hT
              obtain ⟨hTp, hnot0⟩ := Finset.mem_filter.mp hT
              have hcard := (Finset.mem_powersetCard.mp hTp).2
              let U : Finset (Fin n) := Finset.univ.filter (fun x => x.succ ∈ T)
              have hTeq : T = U.image Fin.succ := by
                ext z; cases z using Fin.cases with
                | zero => simp [hnot0]
                | succ x => simp [U, Fin.succ_inj]
              refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hTeq.symm⟩
              rw [hTeq, Finset.card_image_of_injective _ (Fin.succ_injective n)] at hcard
              exact hcard
            · intro U _
              unfold minorDet
              let eqv : U ≃ (U.image Fin.succ) :=
                Equiv.ofBijective (fun x => ⟨x.val.succ, Finset.mem_image_of_mem _ x.property⟩)
                  ⟨fun a b h => Subtype.ext (Fin.succ_inj.mp (congrArg Subtype.val h)),
                   fun ⟨z, hz⟩ => by
                     obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
                     exact ⟨⟨x, hx⟩, rfl⟩⟩
              have h := Matrix.det_reindex_self eqv.symm
                (A.submatrix (fun x : ↥(U.image Fin.succ) => x.val) (fun x : ↥(U.image Fin.succ) => x.val))
              have hcomp : (fun x : ↥(U.image Fin.succ) => x.val) ∘ eqv = (Fin.succ ∘ fun i : U => i.val) := by
                funext x; rfl
              rw [Matrix.reindex_apply, Matrix.submatrix_submatrix] at h
              change (A.submatrix _ _).det = _ at h
              rw [Equiv.symm_symm, hcomp] at h
              exact h
          rw [hbij]
          have hgen : ∀ fs : Finset (Finset (Fin n)),
              ∏ U ∈ fs, minorDet S U ≤ ∏ U ∈ fs, minorDet B U := by
            intro fs; induction fs using Finset.cons_induction with
            | empty => simp
            | cons U fs hU ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              have hstep : minorDet S U ≤ minorDet B U := by
                have hBeq : B.submatrix (fun i : U => i.val) (fun i : U => i.val) =
                    S.submatrix (fun i : U => i.val) (fun i : U => i.val) +
                      d⁻¹ • Matrix.vecMulVec (fun i : U => v i.val) (fun i : U => v i.val) := by
                  ext i j; simp [S, Matrix.vecMulVec_apply]
                unfold minorDet; rw [hBeq]
                let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
                have hS_sub : (S.submatrix (fun i : Fin U.card => (e i).val) (fun i : Fin U.card => (e i).val)).PosDef :=
                  hS.submatrix (Subtype.val_injective.comp e.injective)
                have hle := det_le_det_add_smul_vecMulVec hS_sub (fun i : Fin U.card => v (e i).val) (inv_nonneg.mpr hd.le)
                have he_inv : (fun i => (e i).val) ∘ e.symm = Subtype.val := by
                  funext x; exact congrArg Subtype.val (e.apply_symm_apply x)
                have hr1 : (S.submatrix (fun i : U => i.val) (fun i : U => i.val)).det =
                    (S.submatrix (fun i : Fin U.card => (e i).val) (fun i : Fin U.card => (e i).val)).det := by
                  have h := Matrix.det_reindex_self e (S.submatrix (fun i : Fin U.card => (e i).val) (fun i : Fin U.card => (e i).val))
                  simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix, he_inv] using h
                have hr2 : (S.submatrix (fun i : U => i.val) (fun i : U => i.val) +
                    d⁻¹ • Matrix.vecMulVec (fun i : U => v i.val) (fun i : U => v i.val)).det =
                    (S.submatrix (fun i : Fin U.card => (e i).val) (fun i : Fin U.card => (e i).val) +
                    d⁻¹ • Matrix.vecMulVec (fun i : Fin U.card => v (e i).val) (fun i : Fin U.card => v (e i).val)).det := by
                  let M := S.submatrix (fun i : Fin U.card => (e i).val) (fun i : Fin U.card => (e i).val) +
                    d⁻¹ • Matrix.vecMulVec (fun i : Fin U.card => v (e i).val) (fun i : Fin U.card => v (e i).val)
                  have h := Matrix.det_reindex_self e M
                  have hMeq : Matrix.reindex e e M = S.submatrix (fun i : U => i.val) (fun i : U => i.val) +
                      d⁻¹ • Matrix.vecMulVec (fun i : U => v i.val) (fun i : U => v i.val) := by
                    ext i j; simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply]
                  rw [hMeq] at h; exact h
                rw [hr1, hr2]; exact hle
              exact mul_le_mul hstep ih (Finset.prod_nonneg (fun V _ => (minorDet_pos hS V).le))
                (le_trans (minorDet_pos hS U).le hstep)
          exact hgen _
        have hpascal : Nat.choose (n - 1) (m - 1 - 1) + Nat.choose (n - 1) (m - 1) = Nat.choose n (m - 1) := by
          have hn' : n = (n - 1) + 1 := by omega
          have hm' : m - 1 = (m - 2) + 1 := by omega
          conv_rhs => rw [hn', hm']
          rw [Nat.choose_succ_succ]
          have h1 : m - 1 - 1 = m - 2 := by omega
          rw [h1, hm']
        rw [hpart, hpin, hdet, mul_pow]
        have hS_det_pos : 0 < S.det := hS.det_pos
        have hpin_nn : 0 ≤ d ^ Nat.choose n (m - 1) *
            ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1), minorDet S U :=
          mul_nonneg (pow_nonneg hd.le _) (Finset.prod_nonneg (fun U _ => (minorDet_pos hS U).le))
        calc d ^ Nat.choose n (m - 1) * S.det ^ Nat.choose n (m - 1)
            = d ^ Nat.choose n (m - 1) *
                (S.det ^ Nat.choose (n - 1) (m - 1 - 1) * S.det ^ Nat.choose (n - 1) (m - 1)) := by
              rw [← pow_add, hpascal]
          _ = (d ^ Nat.choose n (m - 1) * S.det ^ Nat.choose (n - 1) (m - 1 - 1)) *
                S.det ^ Nat.choose (n - 1) (m - 1) := by ring
          _ ≤ (d ^ Nat.choose n (m - 1) *
                ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1), minorDet S U) *
                (∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, minorDet S U) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ih1 (pow_nonneg hd.le _)) ih2
                (pow_nonneg hS_det_pos.le _) hpin_nn
          _ ≤ (d ^ Nat.choose n (m - 1) *
                ∏ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1), minorDet S U) *
                (∏ T ∈ P_out, minorDet A T) :=
              mul_le_mul_of_nonneg_left hpout hpin_nn
