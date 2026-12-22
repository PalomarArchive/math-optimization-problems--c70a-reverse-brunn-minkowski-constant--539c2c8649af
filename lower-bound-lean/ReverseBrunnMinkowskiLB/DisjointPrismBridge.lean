module

public import ReverseBrunnMinkowskiLB.BartheVolumeBound
public import ReverseBrunnMinkowskiLB.RBMAsymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


open scoped BigOperators Matrix Pointwise RealInnerProductSpace
open Real Matrix Finset Set MeasureTheory Filter

@[expose] public section

namespace ReverseBrunnMinkowskiLB

def IsSymmConvexBody (n : ℕ) (K : Set (Fin n → ℝ)) : Prop :=
  IsCompact K ∧
  Convex ℝ K ∧
  (interior K).Nonempty ∧
  ∀ x ∈ K, -x ∈ K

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

end ReverseBrunnMinkowskiLB
end

public section

namespace ReverseBrunnMinkowskiLB



private lemma integral_one_sub_pow_zero_one (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / ((m : ℝ) + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -((1 - x) ^ (m + 1) / ((m : ℝ) + 1))) ((1 - t) ^ m) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rw [zero_sub] at h; exact h
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-1)) t :=
      h1.pow (m + 1)
    have h3 := (h2.div_const ((m : ℝ) + 1)).neg
    refine h3.congr_deriv ?_
    have hpos : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 1)]
  simp [zero_pow (Nat.succ_ne_zero m)]

private lemma lintegral_one_sub_abs_pow_Ioo (m : ℕ) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - |t|) ^ m) =
      ENNReal.ofReal (2 / ((m : ℝ) + 1)) := by
  have hcont : Continuous (fun t : ℝ => (1 - |t|) ^ m) :=
    (continuous_const.sub continuous_abs).pow m
  have hint : IntegrableOn (fun t : ℝ => (1 - |t|) ^ m) (Ioo (-1 : ℝ) 1) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        pow_nonneg (sub_nonneg.mpr (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)) m)]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hpos : ∫ t in (0 : ℝ)..1, (1 - |t|) ^ m = 1 / ((m : ℝ) + 1) := by
    rw [← integral_one_sub_pow_zero_one m]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [abs_of_nonneg ht.1]
  have hneg : ∫ t in (-1 : ℝ)..0, (1 - |t|) ^ m = 1 / ((m : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (1 - |t|) ^ m) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, abs_neg] at hcomp
    rw [← hcomp, hpos]
  rw [hneg, hpos]; ring

theorem volume_crossPolytope (n : ℕ) :
    volume (crossPolytope n) = ENNReal.ofReal ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    have heq : crossPolytope 0 = Set.univ := by ext x; simp [crossPolytope]
    have heqU : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    rw [heq, heqU, MeasureTheory.volume_pi_pi]; simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hmeas_cp : MeasurableSet (crossPolytope (m + 1)) :=
      (crossPolytope_isCompact (m + 1)).isClosed.measurableSet
    have hmeas_img : MeasurableSet (e '' crossPolytope (m + 1)) :=
      e.measurableEmbedding.measurableSet_image.mpr hmeas_cp
    have hpre : e ⁻¹' (e '' crossPolytope (m + 1)) = crossPolytope (m + 1) :=
      Set.preimage_image_eq _ e.injective
    have hvol_eq : volume (crossPolytope (m + 1)) = (volume.prod volume) (e '' crossPolytope (m + 1)) := by
      have h := hmp.measure_preimage hmeas_img.nullMeasurableSet
      rw [hpre, Measure.volume_eq_prod] at h
      exact h
    rw [hvol_eq, Measure.prod_apply hmeas_img]
    have hfib : ∀ t : ℝ, Prod.mk t ⁻¹' (e '' crossPolytope (m + 1)) =
        {y : Fin m → ℝ | |t| + ∑ i : Fin m, |y i| ≤ 1} := fun t => by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hx0 : x 0 = t := by
          have := congrArg Prod.fst hxy; simpa [e] using this
        have hxs : ∀ i : Fin m, x i.succ = y i := fun i => by
          have := congrFun (congrArg Prod.snd hxy) i
          simpa [e, Fin.tail] using this
        have hx' : ∑ j : Fin (m + 1), |x j| ≤ 1 := hx
        rw [Fin.sum_univ_succ, hx0] at hx'
        simpa [hxs] using hx'
      · intro hy
        refine ⟨e.symm (t, y), ?_, e.apply_symm_apply (t, y)⟩
        show ∑ j : Fin (m + 1), |e.symm (t, y) j| ≤ 1
        rw [Fin.sum_univ_succ]
        have h0 : e.symm (t, y) 0 = t := by simp [e]
        have hs : ∀ i : Fin m, e.symm (t, y) i.succ = y i := fun i => by simp [e]
        simpa [h0, hs] using hy
    have hslice_ae : (fun t : ℝ => volume (Prod.mk t ⁻¹' (e '' crossPolytope (m + 1)))) =ᵐ[volume]
        Set.indicator (Ioo (-1 : ℝ) 1) (fun t : ℝ => ENNReal.ofReal ((1 - |t|) ^ m) * volume (crossPolytope m)) := by
      have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ -1 ∧ t ≠ 1 := by
        have h1 : ({(-1 : ℝ), 1} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact Set.Countable.measure_zero (Set.to_countable _) volume
        filter_upwards [h1] with t ht
        exact ⟨fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩
      filter_upwards [hne_ae] with t ⟨ht_m1, ht_1⟩
      rw [hfib t]
      by_cases hmem : t ∈ Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hmem]
        have hpos : 0 < 1 - |t| := sub_pos.mpr (abs_lt.mpr hmem)
        have hset : {y : Fin m → ℝ | |t| + ∑ i : Fin m, |y i| ≤ 1} = (1 - |t|) • crossPolytope m := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
          constructor
          · intro hy
            refine ⟨(1 - |t|)⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
            show ∑ i : Fin m, |(1 - |t|)⁻¹ * y i| ≤ 1
            have hsum : ∑ i : Fin m, |(1 - |t|)⁻¹ * y i| = (1 - |t|)⁻¹ * ∑ i : Fin m, |y i| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
            rw [hsum, ← div_eq_inv_mul, div_le_one hpos]; linarith
          · rintro ⟨z, hz, rfl⟩
            have hz' : ∑ i : Fin m, |z i| ≤ 1 := hz
            have hsum : ∑ i : Fin m, |(1 - |t|) * z i| = (1 - |t|) * ∑ i : Fin m, |z i| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos hpos]
            change |t| + ∑ i : Fin m, |(1 - |t|) * z i| ≤ 1
            rw [hsum]; nlinarith
        rw [hset]
        have hsm := MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin m → ℝ))) hpos.le (crossPolytope m)
        simpa [Module.finrank_fin_fun] using hsm
      · rw [Set.indicator_of_notMem hmem]
        have hgt : 1 < |t| := by
          rcases lt_or_ge 1 |t| with h | h
          · exact h
          · exfalso; apply hmem
            have hab := abs_le.mp h
            exact ⟨lt_of_le_of_ne hab.1 (Ne.symm ht_m1), lt_of_le_of_ne hab.2 ht_1⟩
        have hemp : {y : Fin m → ℝ | |t| + ∑ i : Fin m, |y i| ≤ 1} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have hnn : 0 ≤ ∑ i : Fin m, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        rw [hemp, measure_empty]
    rw [lintegral_congr_ae hslice_ae, lintegral_indicator measurableSet_Ioo]
    have hm_f : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - |t|) ^ m)) :=
      ENNReal.measurable_ofReal.comp ((continuous_const.sub continuous_abs).pow m).measurable
    rw [lintegral_mul_const _ hm_f, lintegral_one_sub_abs_pow_Ioo m, ih,
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
    push_cast; field_simp [hm1, hmf]

private lemma isSymmConvexBody_smul {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsSymmConvexBody n K) {c : ℝ} (hc : 0 < c) :
    IsSymmConvexBody n (c • K) := by
  refine ⟨hK.1.smul c, hK.2.1.smul c, ?_, ?_⟩
  · obtain ⟨x0, hx0⟩ := hK.2.2.1
    obtain ⟨U, hUK, hU_open, hx0U⟩ := mem_interior.mp hx0
    refine ⟨c • x0, mem_interior.mpr ⟨c • U, Set.smul_set_mono hUK, ?_, Set.smul_mem_smul_set hx0U⟩⟩
    have hcont : Continuous (fun y : Fin n → ℝ => c⁻¹ • y) := continuous_const_smul c⁻¹
    have heq : c • U = (fun y : Fin n → ℝ => c⁻¹ • y) ⁻¹' U := by
      ext y; simp only [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      · intro hy; exact ⟨c⁻¹ • y, hy, by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
    rw [heq]; exact hU_open.preimage hcont
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.2.2.2 x hx, by simp⟩


private lemma schur_det_fin_succ_general {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (hd : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (A.submatrix Fin.succ Fin.succ -
        (A 0 0)⁻¹ • Matrix.vecMulVec (fun i : Fin r => A i.succ 0) (fun j : Fin r => A 0 j.succ)).det := by
  set d := A 0 0
  set S := A.submatrix Fin.succ Fin.succ -
    d⁻¹ • Matrix.vecMulVec (fun i : Fin r => A i.succ 0) (fun j : Fin r => A 0 j.succ)
  let L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun i j =>
    if i = j then 1
    else if i ≠ 0 ∧ j = 0 then -d⁻¹ * A i 0
    else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h0 : L 0 0 = 1 := by simp [L]
    have hrow0 : ∀ x : Fin r, L 0 x.succ = 0 := fun x => by
      have hne : (0 : Fin (r + 1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
      simp [L, hne]
    have hsub : L.submatrix Fin.succ Fin.succ = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; change L i.succ j.succ = (1 : Matrix (Fin r) (Fin r) ℝ) i j
      simp [L, Matrix.one_apply, Fin.succ_ne_zero]
    simp only [h0, hrow0, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hsub, Matrix.det_one]
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := L * A
  have hM_det : M.det = A.det := by simp [M, Matrix.det_mul, hL_det]
  have hM00 : M 0 0 = d := by
    change ∑ k : Fin (r + 1), L 0 k * A k 0 = d
    rw [Fin.sum_univ_succ]
    have hsum0 : ∑ k : Fin r, L 0 k.succ * A k.succ 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hne : (0 : Fin (r + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp [L, hne]
    rw [hsum0]; simp [L, d]
  have hM_col0 : ∀ i : Fin r, M i.succ 0 = 0 := fun i => by
    change ∑ k : Fin (r + 1), L i.succ k * A k 0 = 0
    rw [Fin.sum_univ_succ]
    have hsum : ∑ j : Fin r, L i.succ j.succ * A j.succ 0 = A i.succ 0 := by simp [L]
    have h0 : L i.succ 0 * A 0 0 = -d⁻¹ * A i.succ 0 * d := by simp [L, d]
    rw [hsum, h0]; field_simp [hd]; ring
  have hM_sub : M.submatrix Fin.succ Fin.succ = S := by
    ext i j
    change ∑ k : Fin (r + 1), L i.succ k * A k j.succ = S i j
    rw [Fin.sum_univ_succ]
    have hsum : ∑ k : Fin r, L i.succ k.succ * A k.succ j.succ = A i.succ j.succ := by simp [L]
    have h0 : L i.succ 0 * A 0 j.succ = -d⁻¹ * A i.succ 0 * A 0 j.succ := by simp [L]
    rw [hsum, h0]; simp [S, Matrix.vecMulVec_apply]; ring
  rw [← hM_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hM00, hM_col0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, hM_sub]

@[expose] noncomputable def gramDet {d m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) : ℝ :=
  (Matrix.of fun (i j : S) => ⟪v i.val, v j.val⟫).det

private lemma addSegs_zero {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (A : Set E) (v : Fin 0 → E) : addSegs A v = A := by
  ext x; constructor
  · rintro ⟨a, ha, t, _, rfl⟩; simpa using ha
  · intro hx; exact ⟨x, hx, Fin.elim0, fun j => j.elim0, by simp⟩

private lemma addSegs_succ {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (A : Set E) {m : ℕ} (v : Fin (m + 1) → E) :
    addSegs A v = addSegs A (fun i : Fin m => v i.castSucc) + seg01 (v (Fin.last m)) := by
  ext x; constructor
  · rintro ⟨a, ha, t, ht, rfl⟩
    refine ⟨a + ∑ i : Fin m, t i.castSucc • v i.castSucc,
      ⟨a, ha, fun i => t i.castSucc, fun i => ht i.castSucc, rfl⟩,
      t (Fin.last m) • v (Fin.last m), ⟨t (Fin.last m), ht (Fin.last m), rfl⟩, ?_⟩
    dsimp only
    rw [Fin.sum_univ_castSucc, add_assoc]
  · rintro ⟨y, ⟨a, ha, t', ht', rfl⟩, s, ⟨tl, htl, rfl⟩, rfl⟩
    refine ⟨a, ha, Fin.snoc t' tl, fun j => Fin.lastCases (by simpa using htl) (fun i => by simpa using ht' i) j, ?_⟩
    dsimp only
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma addSegs_isCompact {d m : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsCompact (addSegs A v) := by
  induction m with
  | zero => rw [addSegs_zero]; exact hA
  | succ m ih =>
    rw [addSegs_succ]
    have hseg : IsCompact (seg01 (v (Fin.last m))) := by
      have heq : seg01 (v (Fin.last m)) = (fun t : ℝ => t • v (Fin.last m)) '' Icc (0 : ℝ) 1 := by
        ext x; simp [seg01, eq_comm]
      rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
    exact (ih (fun i => v i.castSucc)).add hseg

private lemma addSegs_image_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) (A : Set E) {m : ℕ} (v : Fin m → E) :
    L '' addSegs A v = addSegs (L '' A) (fun j => L (v j)) := by
  ext y; constructor
  · rintro ⟨x, ⟨a, ha, t, ht, rfl⟩, rfl⟩
    refine ⟨L a, ⟨a, ha, rfl⟩, t, ht, ?_⟩
    rw [map_add, map_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ => map_smul L (t j) (v j)
  · rintro ⟨fa, ⟨a, ha, rfl⟩, t, ht, rfl⟩
    refine ⟨a + ∑ j : Fin m, t j • v j, ⟨a, ha, t, ht, rfl⟩, ?_⟩
    rw [map_add, map_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ => map_smul L (t j) (v j)

private lemma gramDet_insert_last_ortho {d' m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (d' + 1)))
    (hw : v (Fin.last m) ≠ 0)
    (b : OrthonormalBasis (Fin (d' + 1)) ℝ (EuclideanSpace ℝ (Fin (d' + 1))))
    (hbLast : b (Fin.last d') = (‖v (Fin.last m)‖⁻¹) • v (Fin.last m))
    (proj : EuclideanSpace ℝ (Fin (d' + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d'))
    (hproj : ∀ x, proj x = WithLp.toLp 2 (fun i : Fin d' => b.repr x i.castSucc))
    (S' : Finset (Fin m)) :
    Real.sqrt (gramDet v (insert (Fin.last m) (S'.map Fin.castSuccEmb))) =
      ‖v (Fin.last m)‖ * Real.sqrt (gramDet (fun i : Fin m => proj (v i.castSucc)) S') := by
  set w := v (Fin.last m)
  set S : Finset (Fin (m + 1)) := insert (Fin.last m) (S'.map Fin.castSuccEmb)
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnot : Fin.last m ∉ S'.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply]
    rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  let e' : Fin S'.card ≃ S' := S'.equivFin.symm
  let e : Fin (S'.card + 1) ≃ S :=
    { toFun := Fin.cons ⟨Fin.last m, Finset.mem_insert_self _ _⟩
        (fun i => ⟨(e' i).val.castSucc, Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨(e' i).val, (e' i).property, rfl⟩)⟩)
      invFun := fun s =>
        if h : s.val = Fin.last m then 0
        else
          have hmem : s.val ∈ S'.map Fin.castSuccEmb :=
            (Finset.mem_insert.mp s.property).resolve_left h
          let j : Fin m := s.val.castPred h
          have hj : j ∈ S' := by
            obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp hmem
            have : i = j := Fin.castSucc_injective m (by simpa [j] using hij)
            rwa [← this]
          (e'.symm ⟨j, hj⟩).succ
      left_inv := fun k => Fin.cases (by simp) (fun i => by
        have hne : (e' i).val.castSucc ≠ Fin.last m := Fin.castSucc_ne_last _
        simp only [Fin.cons_succ, hne, ↓reduceDIte]
        congr 1
        exact (Equiv.symm_apply_eq e').mpr (Subtype.ext (Fin.castPred_castSucc hne))) k
      right_inv := fun s => by
        by_cases h : s.val = Fin.last m
        · simp only [h, ↓reduceDIte, Fin.cons_zero]; exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte, Fin.cons_succ, Equiv.apply_symm_apply]
          exact Subtype.ext (Fin.castSucc_castPred s.val h) }
  have hinner_split : ∀ x y : EuclideanSpace ℝ (Fin (d' + 1)),
      ⟪x, y⟫ = ⟪proj x, proj y⟫ + (‖w‖ ^ 2)⁻¹ * ⟪w, x⟫ * ⟪w, y⟫ := fun x y => by
    have h1 : ⟪x, y⟫ = ⟪b.repr x, b.repr y⟫ := (b.repr.inner_map_map x y).symm
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
    have hfst : ∑ i : Fin d', (b.repr y).ofLp i.castSucc * (star (b.repr x).ofLp) i.castSucc = ⟪proj x, proj y⟫ := by
      rw [hproj x, hproj y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rfl
    have hlast_x : b.repr x (Fin.last d') = ‖w‖⁻¹ * ⟪w, x⟫ := by
      rw [b.repr_apply_apply, hbLast, inner_smul_left]; simp
    have hlast_y : b.repr y (Fin.last d') = ‖w‖⁻¹ * ⟪w, y⟫ := by
      rw [b.repr_apply_apply, hbLast, inner_smul_left]; simp
    rw [hfst, star_trivial, hlast_x, hlast_y]
    field_simp [hnw_pos.ne']
  set G : Matrix (Fin (S'.card + 1)) (Fin (S'.card + 1)) ℝ :=
    (Matrix.of fun (i j : S) => ⟪v i.val, v j.val⟫).submatrix e e
  have hdet_G : gramDet v S = G.det := by
    dsimp only [gramDet, G]
    exact (Matrix.det_reindex_self e.symm _).symm
  have hG00 : G 0 0 = ‖w‖ ^ 2 := by
    simp only [G, Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.coe_fn_mk, Fin.cons_zero]
    exact real_inner_self_eq_norm_sq w
  have hG00_ne : G 0 0 ≠ 0 := by rw [hG00]; positivity
  have hschur := schur_det_fin_succ_general G hG00_ne
  have hsub_eq : G.submatrix Fin.succ Fin.succ -
      (G 0 0)⁻¹ • Matrix.vecMulVec (fun i : Fin S'.card => G i.succ 0) (fun j : Fin S'.card => G 0 j.succ) =
      (Matrix.of fun (i j : S') => ⟪proj (v i.val.castSucc), proj (v j.val.castSucc)⟫).submatrix e' e' := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.of_apply, hG00]
    change ⟪v (e' i).val.castSucc, v (e' j).val.castSucc⟫ -
        (‖w‖ ^ 2)⁻¹ * (⟪v (e' i).val.castSucc, w⟫ * ⟪w, v (e' j).val.castSucc⟫) =
      ⟪proj (v (e' i).val.castSucc), proj (v (e' j).val.castSucc)⟫
    rw [hinner_split (v (e' i).val.castSucc) (v (e' j).val.castSucc), real_inner_comm (v (e' i).val.castSucc) w]
    ring
  have hdet_G' : gramDet (fun i : Fin m => proj (v i.castSucc)) S' =
      ((Matrix.of fun (i j : S') => ⟪proj (v i.val.castSucc), proj (v j.val.castSucc)⟫).submatrix e' e').det := by
    dsimp only [gramDet]
    exact (Matrix.det_reindex_self e'.symm _).symm
  rw [hdet_G, hschur, hsub_eq, hG00, ← hdet_G', Real.sqrt_mul (sq_nonneg ‖w‖),
      Real.sqrt_sq (norm_nonneg w)]

theorem addSegs_volume_ge_gram_sum {k : ℕ} (L : ENNReal) :
    ∀ (m d : ℕ) (_hkd : k ≤ d)
      (A : Set (EuclideanSpace ℝ (Fin d))) (_hA : IsCompact A)
      (v : Fin m → EuclideanSpace ℝ (Fin d))
      (_hL : ∀ (P : Matrix (Fin k) (Fin d) ℝ), P * Pᵀ = 1 →
        L ≤ volume ((fun x : EuclideanSpace ℝ (Fin d) => P.mulVec x.ofLp) '' A)),
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (d - k),
        ENNReal.ofReal (Real.sqrt (gramDet v S))) * L ≤
      volume (addSegs A v) := by
  intro m
  induction m with
  | zero =>
    intro d hkd A _hA v hL
    rw [addSegs_zero]
    rcases Nat.eq_or_lt_of_le hkd with rfl | hlt
    · simp only [Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton]
      have hdet0 : gramDet v ∅ = 1 := by
        unfold gramDet; exact Matrix.det_isEmpty
      rw [hdet0, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
      have h1 := hL (1 : Matrix (Fin k) (Fin k) ℝ) (by simp)
      have himg : ((fun x : EuclideanSpace ℝ (Fin k) => (1 : Matrix (Fin k) (Fin k) ℝ).mulVec x.ofLp) '' A) =
          (EuclideanSpace.equiv (Fin k) ℝ) '' A := by
        ext y; simp only [Set.mem_image, Matrix.one_mulVec]; rfl
      rw [himg] at h1
      have hmp := PiLp.volume_preserving_ofLp (Fin k)
      have hmeas : MeasurableSet ((EuclideanSpace.equiv (Fin k) ℝ) '' A) :=
        (_hA.image (EuclideanSpace.equiv (Fin k) ℝ).continuous).isClosed.measurableSet
      have hpre : WithLp.ofLp ⁻¹' ((EuclideanSpace.equiv (Fin k) ℝ) '' A) = A :=
        Set.preimage_image_eq A (EuclideanSpace.equiv (Fin k) ℝ).injective
      have heq := hmp.measure_preimage hmeas.nullMeasurableSet
      rw [hpre] at heq
      rwa [heq]
    · have hemp : ((Finset.univ : Finset (Fin 0)).powersetCard (d - k)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hc := (Finset.mem_powersetCard.mp hS).2
        have h0 : S.card ≤ 0 := by simpa using Finset.card_le_univ S
        omega
      rw [hemp, Finset.sum_empty, zero_mul]; exact bot_le
  | succ m ih =>
    intro d hkd A hA v hL
    set v' : Fin m → EuclideanSpace ℝ (Fin d) := fun i => v i.castSucc
    set w : EuclideanSpace ℝ (Fin d) := v (Fin.last m)
    rw [addSegs_succ]
    set P := (Finset.univ : Finset (Fin (m + 1))).powersetCard (d - k)
    set T0 := P.filter (fun S => Fin.last m ∉ S)
    set T1 := P.filter (fun S => Fin.last m ∈ S)
    have hsplit : ∑ S ∈ P, ENNReal.ofReal (Real.sqrt (gramDet v S)) =
        (∑ S ∈ T0, ENNReal.ofReal (Real.sqrt (gramDet v S))) +
        (∑ S ∈ T1, ENNReal.ofReal (Real.sqrt (gramDet v S))) := by
      dsimp only [T0, T1]
      rw [add_comm (∑ S ∈ P.filter (fun S => Fin.last m ∉ S), ENNReal.ofReal (Real.sqrt (gramDet v S)))]
      exact (Finset.sum_filter_add_sum_filter_not P (fun S => Fin.last m ∈ S) _).symm
    have hT0_eq : ∑ S ∈ T0, ENNReal.ofReal (Real.sqrt (gramDet v S)) =
        ∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard (d - k),
          ENNReal.ofReal (Real.sqrt (gramDet v' S')) := by
      refine Finset.sum_bij'
        (fun S hS => S.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective m h))
        (fun S' _ => S'.map Fin.castSuccEmb)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        have hP := (Finset.mem_filter.mp hS).1
        have hnot := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_powersetCard] at hP ⊢
        refine ⟨Finset.subset_univ _, ?_⟩
        have hmap_eq : (S.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective m h)).map
            Fin.castSuccEmb = S := by
          ext x; simp only [Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact Finset.mem_preimage.mp hi
          · intro hx
            have hne : x ≠ Fin.last m := fun h => hnot (h ▸ hx)
            exact ⟨x.castPred hne, Finset.mem_preimage.mpr (by simpa [Fin.castSucc_castPred] using hx), Fin.castSucc_castPred x hne⟩
        have hc := congrArg Finset.card hmap_eq
        rw [Finset.card_map] at hc; rw [hc, hP.2]
      · intro S' hS'
        rw [Finset.mem_powersetCard] at hS'
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS'.2]⟩, ?_⟩
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
      · intro S hS
        have hnot := (Finset.mem_filter.mp hS).2
        ext x; simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact Finset.mem_preimage.mp hi
        · intro hx
          have hne : x ≠ Fin.last m := fun h => hnot (h ▸ hx)
          exact ⟨x.castPred hne, Finset.mem_preimage.mpr (by simpa [Fin.castSucc_castPred] using hx), Fin.castSucc_castPred x hne⟩
      · intro S' _
        ext i; constructor
        · intro hi
          obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp (Finset.mem_preimage.mp hi)
          exact Fin.castSucc_injective m (by simpa using hji) ▸ hj
        · intro hi
          exact Finset.mem_preimage.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      · intro S hS
        have hnot := (Finset.mem_filter.mp hS).2
        congr 2; unfold gramDet
        let S' := S.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective m h)
        let e : S' ≃ S :=
          { toFun := fun i => ⟨i.val.castSucc, Finset.mem_preimage.mp i.property⟩
            invFun := fun j =>
              have hne : j.val ≠ Fin.last m := fun h => hnot (h ▸ j.property)
              ⟨j.val.castPred hne, Finset.mem_preimage.mpr (by simp [Fin.castSucc_castPred, j.property])⟩
            left_inv := fun i => Subtype.ext (Fin.castPred_castSucc (Fin.castSucc_ne_last i.val))
            right_inv := fun j => Subtype.ext (Fin.castSucc_castPred j.val (fun h => hnot (h ▸ j.property))) }
        have hre : (Matrix.of fun (i j : S') => ⟪v' i.val, v' j.val⟫) =
            (Matrix.of fun (i j : S) => ⟪v i.val, v j.val⟫).submatrix e e := by
          ext i j; rfl
        rw [hre]
        exact (Matrix.det_reindex_self e.symm _).symm
    have hIH0 : (∑ S ∈ T0, ENNReal.ofReal (Real.sqrt (gramDet v S))) * L ≤ volume (addSegs A v') := by
      rw [hT0_eq]; exact ih d hkd A hA v' hL
    rcases Nat.eq_or_lt_of_le hkd with rfl | hlt
    ·
      have hT1_emp : T1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have h2 := (Finset.mem_filter.mp hS).2
        have : S = ∅ := Finset.card_eq_zero.mp (by simpa using h1)
        subst this; exact Finset.notMem_empty _ h2
      rw [hsplit, hT1_emp, Finset.sum_empty, add_zero]
      have hsub : addSegs A v' ⊆ addSegs A v' + seg01 w :=
        fun x hx => ⟨x, hx, 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by simp⟩
      exact hIH0.trans (measure_mono hsub)
    ·
      obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, by omega⟩
      have hkd' : k ≤ d' := by omega
      by_cases hw0 : w = 0
      ·
        have hT1_zero : ∑ S ∈ T1, ENNReal.ofReal (Real.sqrt (gramDet v S)) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          have hmem : Fin.last m ∈ S := (Finset.mem_filter.mp hS).2
          have hdet0 : gramDet v S = 0 := by
            unfold gramDet
            refine Matrix.det_eq_zero_of_row_eq_zero ⟨Fin.last m, hmem⟩ fun j => ?_
            simp [w] at hw0; simp [hw0]
          simp [hdet0]
        rw [hsplit, hT1_zero, add_zero]
        change _ ≤ volume (addSegs A v' + seg01 w)
        rw [hw0, volume_add_seg01_zero]
        exact hIH0
      ·
        have hA'_comp : IsCompact (addSegs A v') := addSegs_isCompact hA v'
        obtain ⟨b, φ, hbLast, _hφv, hφ_fst, _hφ_snd, hmp⟩ := exists_ortho_split_mp hw0
        let proj : EuclideanSpace ℝ (Fin (d' + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d') :=
          (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin d')) ℝ).comp φ.toLinearMap
        have hproj_eq : ∀ x, proj x = WithLp.toLp 2 (fun i : Fin d' => b.repr x i.castSucc) := hφ_fst
        have hextr : volume (addSegs A v') + ENNReal.ofReal ‖w‖ * volume (proj '' addSegs A v') ≤
            volume (addSegs A v' + seg01 w) := by
          have hcont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
          have hφA' : IsCompact (φ '' addSegs A v') := hA'_comp.image hcont
          have hseg_eq : φ '' (addSegs A v' + seg01 w) =
              φ '' addSegs A v' + ({0} : Set (EuclideanSpace ℝ (Fin d'))) ×ˢ Icc (0 : ℝ) ‖w‖ := by
            ext p; constructor
            · rintro ⟨x, ⟨a, ha, s, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
              refine ⟨φ a, ⟨a, ha, rfl⟩, (0, t * ‖w‖), ⟨rfl, ?_⟩, ?_⟩
              · exact ⟨mul_nonneg ht.1 (norm_nonneg w), mul_le_of_le_one_left (norm_nonneg w) ht.2⟩
              · rw [map_add, map_smul, _hφv]; ext <;> simp
            · rintro ⟨pa, ⟨a, ha, rfl⟩, ⟨e, r⟩, ⟨he, hr⟩, rfl⟩
              rw [Set.mem_singleton_iff] at he; subst he
              have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
              refine ⟨a + (r / ‖w‖) • w, ⟨a, ha, (r / ‖w‖) • w,
                ⟨r / ‖w‖, ⟨div_nonneg hr.1 hnw.le, (div_le_one hnw).mpr hr.2⟩, rfl⟩, rfl⟩, ?_⟩
              rw [map_add, map_smul, _hφv]; ext <;> simp [div_mul_cancel₀ _ hnw.ne']
          have hmeas_eq : ∀ S : Set (EuclideanSpace ℝ (Fin (d' + 1))),
              IsCompact S → (volume.prod volume) (φ '' S) = volume S := fun S hS => by
            have hpre : φ ⁻¹' (φ '' S) = S := Set.preimage_image_eq S φ.injective
            have hm : MeasurableSet (φ '' S) := (hS.image hcont).isClosed.measurableSet
            rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre]
          have hseg_comp : IsCompact (seg01 w) := by
            have heq : seg01 w = (fun t : ℝ => t • w) '' Icc (0 : ℝ) 1 := by ext x; simp [seg01, eq_comm]
            rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
          have hfst_img : Prod.fst '' (φ '' addSegs A v') = proj '' addSegs A v' := by
            ext y; simp [proj, Set.mem_image]
          have hstep := measure_prod_add_vertical_ge (volume : Measure (EuclideanSpace ℝ (Fin d'))) hφA' (norm_nonneg w)
          rw [hmeas_eq _ hA'_comp, ← hseg_eq, hmeas_eq _ (hA'_comp.add hseg_comp), hfst_img] at hstep
          exact hstep
        have hprojA_comp : IsCompact (proj '' A) := hA.image proj.continuous_of_finiteDimensional
        have hL_proj : ∀ (Q : Matrix (Fin k) (Fin d') ℝ), Q * Qᵀ = 1 →
            L ≤ volume ((fun y : EuclideanSpace ℝ (Fin d') => Q.mulVec y.ofLp) '' (proj '' A)) := by
          intro Q hQ
          let R : Matrix (Fin d') (Fin (d' + 1)) ℝ := Matrix.of fun i j => (b i.castSucc).ofLp j
          have hR_mul : ∀ x : EuclideanSpace ℝ (Fin (d' + 1)), (proj x).ofLp = R.mulVec x.ofLp := fun x => by
            ext i
            rw [hproj_eq x]
            change b.repr x i.castSucc = ∑ j : Fin (d' + 1), (b i.castSucc).ofLp j * x.ofLp j
            rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
          have hRRT : R * Rᵀ = 1 := by
            ext i l
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, R]
            have horth := (orthonormal_iff_ite.mp b.orthonormal) i.castSucc l.castSucc
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
            have heq : (∑ j : Fin (d' + 1), (b i.castSucc).ofLp j * (b l.castSucc).ofLp j) =
                ∑ j : Fin (d' + 1), (b l.castSucc).ofLp j * (star (b i.castSucc).ofLp) j :=
              Finset.sum_congr rfl fun j _ => by simp [mul_comm]
            rw [heq, horth]
            simp [Fin.castSucc_inj]
          have hQR_orth : (Q * R) * (Q * R)ᵀ = 1 := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R Rᵀ Qᵀ, hRRT, Matrix.one_mul, hQ]
          have himg_eq : ((fun y : EuclideanSpace ℝ (Fin d') => Q.mulVec y.ofLp) '' (proj '' A)) =
              ((fun x : EuclideanSpace ℝ (Fin (d' + 1)) => (Q * R).mulVec x.ofLp) '' A) := by
            ext z; simp only [Set.mem_image]
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨x, hx, by rw [hR_mul x, Matrix.mulVec_mulVec]⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨proj x, ⟨x, hx, rfl⟩, by rw [hR_mul x, Matrix.mulVec_mulVec]⟩
          rw [himg_eq]; exact hL (Q * R) hQR_orth
        have hIH1 := ih d' hkd' (proj '' A) hprojA_comp (fun i => proj (v' i)) hL_proj
        have hT1_eq : ∑ S ∈ T1, ENNReal.ofReal (Real.sqrt (gramDet v S)) =
            ENNReal.ofReal ‖w‖ *
              ∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard (d' - k),
                ENNReal.ofReal (Real.sqrt (gramDet (fun i => proj (v' i)) S')) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij'
            (fun S hS => (S.erase (Fin.last m)).preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective m h))
            (fun S' _ => insert (Fin.last m) (S'.map Fin.castSuccEmb))
            ?_ ?_ ?_ ?_ ?_
          · intro S hS
            have hP := (Finset.mem_filter.mp hS).1
            have hmem := (Finset.mem_filter.mp hS).2
            rw [Finset.mem_powersetCard] at hP ⊢
            refine ⟨Finset.subset_univ _, ?_⟩
            have hmap_eq : ((S.erase (Fin.last m)).preimage Fin.castSucc
                (fun a _ b _ h => Fin.castSucc_injective m h)).map Fin.castSuccEmb =
                S.erase (Fin.last m) := by
              ext x; simp only [Finset.mem_map, Fin.castSuccEmb_apply]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact Finset.mem_preimage.mp hi
              · intro hx
                have hne : x ≠ Fin.last m := (Finset.mem_erase.mp hx).1
                exact ⟨x.castPred hne, Finset.mem_preimage.mpr (by simpa [Fin.castSucc_castPred] using hx), Fin.castSucc_castPred x hne⟩
            have hc := congrArg Finset.card hmap_eq
            rw [Finset.card_map, Finset.card_erase_of_mem hmem, hP.2] at hc
            omega
          · intro S' hS'
            rw [Finset.mem_powersetCard] at hS'
            have hnot : Fin.last m ∉ S'.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply]
              rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hS'.2]; omega
          · intro S hS
            have hmem := (Finset.mem_filter.mp hS).2
            ext x; simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro (rfl | ⟨i, hi, rfl⟩)
              · exact hmem
              · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hi)).2
            · intro hx
              by_cases h : x = Fin.last m
              · exact Or.inl h
              · exact Or.inr ⟨x.castPred h,
                  Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨by simpa [Fin.castSucc_castPred] using h,
                    by simpa [Fin.castSucc_castPred] using hx⟩),
                  Fin.castSucc_castPred x h⟩
          · intro S' _
            have hnot : Fin.last m ∉ S'.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply]
              rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
            ext i; simp only [Finset.erase_insert hnot, Finset.mem_preimage, Finset.mem_map, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨j, hj, hji⟩; exact Fin.castSucc_injective m hji ▸ hj
            · intro hi; exact ⟨i, hi, rfl⟩
          · intro S hS
            have hmem := (Finset.mem_filter.mp hS).2
            set S' := (S.erase (Fin.last m)).preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective m h)
            have hSeq : S = insert (Fin.last m) (S'.map Fin.castSuccEmb) := by
              ext x; simp only [S', Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
              constructor
              · intro hx
                by_cases h : x = Fin.last m
                · exact Or.inl h
                · exact Or.inr ⟨x.castPred h,
                    Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨by simpa [Fin.castSucc_castPred] using h,
                      by simpa [Fin.castSucc_castPred] using hx⟩),
                    Fin.castSucc_castPred x h⟩
              · rintro (rfl | ⟨i, hi, rfl⟩)
                · exact hmem
                · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hi)).2
            conv_lhs => rw [hSeq]
            rw [gramDet_insert_last_ortho v hw0 b hbLast proj hproj_eq S', ENNReal.ofReal_mul (norm_nonneg w)]
        rw [hsplit, add_mul, hT1_eq, mul_assoc]
        have hstep1 : ENNReal.ofReal ‖w‖ *
            ((∑ S' ∈ (Finset.univ : Finset (Fin m)).powersetCard (d' - k),
              ENNReal.ofReal (Real.sqrt (gramDet (fun i => proj (v' i)) S'))) * L) ≤
            ENNReal.ofReal ‖w‖ * volume (proj '' addSegs A v') := by
          rw [addSegs_image_linear proj A v']
          exact mul_le_mul_of_nonneg_left hIH1 bot_le
        exact (add_le_add hIH0 hstep1).trans hextr


theorem ortho_proj_crossPolytope_volume_lb {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) (P : Matrix (Fin k) (Fin n) ℝ) (hP : P * Pᵀ = 1) :
    ENNReal.ofReal (a ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ))))) ≤
      volume ((fun x : EuclideanSpace ℝ (Fin n) => P.mulVec x.ofLp) ''
        ((WithLp.toLp 2) '' (a • crossPolytope n))) := by
  let colSq : Fin n → ℝ := fun i => ∑ r : Fin k, (P r i) ^ 2
  have hcolSq_nn : ∀ i, 0 ≤ colSq i := fun i => Finset.sum_nonneg fun r _ => sq_nonneg _
  have hcolSq_sum : ∑ i : Fin n, colSq i = (k : ℝ) := by
    have htr : (P * Pᵀ).trace = (k : ℝ) := by rw [hP, Matrix.trace_one, Fintype.card_fin]
    rw [← htr]; dsimp only [colSq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  let I : Finset (Fin n) := Finset.univ.filter fun i => 0 < colSq i
  let n' : ℕ := I.card
  have hn'_le : n' ≤ n := by simpa [n'] using Finset.card_le_univ I
  have hn'_pos : 1 ≤ n' := by
    by_contra h0; push Not at h0
    have hemp : I = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall0 : ∀ i : Fin n, colSq i = 0 := fun i => by
      have hnot : ¬(0 < colSq i) := fun hpos =>
        Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      exact le_antisymm (le_of_not_gt hnot) (hcolSq_nn i)
    have hsum0 : ∑ i : Fin n, colSq i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    rw [hcolSq_sum] at hsum0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith
  let eI : Fin n' ≃ I := I.equivFin.symm
  let c' : Fin n' → ℝ := fun j => colSq (eI j).val
  have hc'_pos : ∀ j : Fin n', 0 < c' j := fun j => (Finset.mem_filter.mp (eI j).property).2
  let u' : Fin n' → (Fin k → ℝ) := fun j r => (Real.sqrt (c' j))⁻¹ * P r (eI j).val
  have hParseval : IsParsevalFrame c' u' := by
    refine ⟨fun j => (hc'_pos j).le, fun j => ?_, ?_⟩
    · dsimp only [u', c']
      have hsq : Real.sqrt (colSq (eI j).val) ^ 2 = colSq (eI j).val :=
        Real.sq_sqrt (hcolSq_nn _)
      have hpos : 0 < colSq (eI j).val := hc'_pos j
      calc ∑ r : Fin k, ((Real.sqrt (colSq (eI j).val))⁻¹ * P r (eI j).val) ^ 2
          = (Real.sqrt (colSq (eI j).val) ^ 2)⁻¹ * ∑ r : Fin k, (P r (eI j).val) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = (colSq (eI j).val)⁻¹ * colSq (eI j).val := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    · ext r s
      rw [← hP, Matrix.sum_apply, Matrix.mul_apply]
      have hsum_I : ∑ i : Fin n, P r i * Pᵀ i s = ∑ i ∈ I, P r i * P s i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < colSq i)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬0 < colSq i), P r i * Pᵀ i s = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hci0 : colSq i = 0 :=
            le_antisymm (le_of_not_gt (Finset.mem_filter.mp hi).2) (hcolSq_nn i)
          have hri0 : P r i = 0 := by
            have hle : (P r i) ^ 2 ≤ colSq i :=
              Finset.single_le_sum (fun t _ => sq_nonneg (P t i)) (Finset.mem_univ r)
            exact sq_eq_zero_iff.mp (le_antisymm (hle.trans hci0.le) (sq_nonneg _))
          simp [hri0]
        rw [hzero, add_zero]; rfl
      rw [hsum_I]
      have hbij : ∑ j : Fin n', (c' j • Matrix.vecMulVec (u' j) (u' j)) r s =
          ∑ j : Fin n', P r (eI j).val * P s (eI j).val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, u']
        have hpos : 0 < c' j := hc'_pos j
        have hne : Real.sqrt (c' j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]; rw [show Real.sqrt (c' j) ^ 2 = c' j from Real.sq_sqrt hpos.le]
      rw [hbij]
      exact (Finset.sum_equiv eI (by intro j; simp) (fun j _ => rfl)).trans (Finset.sum_coe_sort I fun i => P r i * P s i)
  have hsub : a • projCrossPolytope c' u' ⊆
      (fun x : EuclideanSpace ℝ (Fin n) => P.mulVec x.ofLp) ''
        ((WithLp.toLp 2) '' (a • crossPolytope n)) := by
    rintro _ ⟨y, ⟨x', hx', rfl⟩, rfl⟩
    let x : Fin n → ℝ := fun i => if hi : i ∈ I then x' (eI.symm ⟨i, hi⟩) else 0
    have hx_mem : x ∈ crossPolytope n := by
      show ∑ i : Fin n, |x i| ≤ 1
      have hsum : ∑ i : Fin n, |x i| = ∑ j : Fin n', |x' j| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ I)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), |x i| = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hni : i ∉ I := (Finset.mem_filter.mp hi).2
            simp [x, hni]
        rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort I fun i => |x i|]
        refine Finset.sum_equiv eI.symm (by intro i; simp) ?_
        intro i _
        simp [x, i.property]
      rw [hsum]; exact hx'
    refine ⟨WithLp.toLp 2 (a • x), ⟨a • x, ⟨x, hx_mem, rfl⟩, rfl⟩, ?_⟩
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hsplit : ∑ i : Fin n, P r i * (a * x i) = ∑ i ∈ I, P r i * (a * x i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ I)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i => i ∉ I), P r i * (a * x i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hni : i ∉ I := (Finset.mem_filter.mp hi).2
          simp [x, hni]
      rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit]
    symm
    refine (Finset.sum_equiv eI (by intro j; simp) ?_).trans
      (Finset.sum_coe_sort I fun i => P r i * (a * x i))
    intro j _
    have hmem : (eI j).val ∈ I := (eI j).property
    have hxval : x (eI j).val = x' j := by
      dsimp only [x]; rw [dite_eq_left hmem]; simp
    rw [hxval]; dsimp only [u']
    have hne : Real.sqrt (c' j) ≠ 0 := (Real.sqrt_pos.mpr (hc'_pos j)).ne'
    field_simp [hne]
  have hlb := projCrossPolytope_volume_lb hk hn'_pos hParseval hc'_pos
  have hexp_mono :
      (n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ))) ≤
      (n' : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n' : ℝ))) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn'_posR : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos
    have hleR : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le
    have h1 : (n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ))) =
        -(n : ℝ) / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * (k : ℝ) := by
      field_simp [hn_pos.ne']
    have h2 : (n' : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n' : ℝ))) =
        -(n' : ℝ) / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * (k : ℝ) := by
      field_simp [hn'_posR.ne']
    rw [h1, h2, neg_div, neg_div]
    have hdiv : (n' : ℝ) / (2 * Real.exp 1) ≤ (n : ℝ) / (2 * Real.exp 1) :=
      div_le_div_of_nonneg_right hleR (by positivity)
    linarith
  have hlb_n : ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ)))) ≤
      (volume (projCrossPolytope c' u')).toReal :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_mono) (by positivity)).trans hlb
  have hK_fin : volume (projCrossPolytope c' u') ≠ ⊤ :=
    (projCrossPolytope_isCompact c' u').measure_lt_top.ne
  have hlb_enn : ENNReal.ofReal (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ))))) ≤
      volume (projCrossPolytope c' u') := by
    rw [← ENNReal.ofReal_toReal hK_fin]
    exact ENNReal.ofReal_le_ofReal hlb_n
  have hsmul : volume (a • projCrossPolytope c' u') = ENNReal.ofReal (a ^ k) * volume (projCrossPolytope c' u') := by
    have h := MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ))) ha.le (projCrossPolytope c' u')
    simpa [Module.finrank_fin_fun] using h
  calc ENNReal.ofReal (a ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ)))))
      = ENNReal.ofReal (a ^ k) * ENNReal.ofReal (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ))))) := by
        rw [mul_assoc, ENNReal.ofReal_mul (pow_nonneg ha.le k)]
    _ ≤ ENNReal.ofReal (a ^ k) * volume (projCrossPolytope c' u') :=
        mul_le_mul_of_nonneg_left hlb_enn bot_le
    _ = volume (a • projCrossPolytope c' u') := hsmul.symm
    _ ≤ volume ((fun x : EuclideanSpace ℝ (Fin n) => P.mulVec x.ofLp) ''
          ((WithLp.toLp 2) '' (a • crossPolytope n))) := measure_mono hsub


theorem reverse_brunn_minkowski_ge_main (C : ℝ) (hC : AdmissibleRBM C) :
    (120281 : ℝ) / 100000 ≤ C := by
  refine rbm_const_ge_120281_of_finite_v2 hC.1 ?_
  filter_upwards [eventually_ge_atTop 4] with n hn4
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have he_lt : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have he_gt : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  set k : ℕ := Nat.floor ((n : ℝ) / Real.exp 1)
  have hk1 : 1 ≤ k := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), one_mul]
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    exact Nat.le_floor (by simpa using hge1)
  have hkn : k < n := by
    have h1 : (k : ℝ) ≤ (n : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / Real.exp 1 < (n : ℝ) := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]
      nlinarith
    have h3 : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 h2
    exact_mod_cast h3
  set t : ℝ := (k : ℝ) / (n : ℝ)
  have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr hk1) hn_pos
  have ht_lt1 : t < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  set a : ℝ := t * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2
  set b : ℝ := (1 - t) / 2
  have ha_pos : 0 < a := by
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    dsimp only [a]; positivity
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hB1 : IsSymmConvexBody n (b • unitCube n) :=
    isSymmConvexBody_smul ⟨unitCube_isCompact n, unitCube_convex n, unitCube_interior_nonempty n, unitCube_symm n⟩ hb_pos
  have hB2 : IsSymmConvexBody n (a • crossPolytope n) :=
    isSymmConvexBody_smul ⟨crossPolytope_isCompact n, crossPolytope_convex n, crossPolytope_interior_nonempty n, crossPolytope_symm n⟩ ha_pos
  obtain ⟨u, hdet_u, hrbm_u⟩ := hC.2 n hn1 (b • unitCube n) (a • crossPolytope n) hB1 hB2
  set U : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' u
  have hU_det : |U.det| = 1 := by
    dsimp only [U]; rw [LinearMap.det_toMatrix']; exact hdet_u
  have hvol_B1 : (volume (b • unitCube n)).toReal ^ (1 / (n : ℝ)) = 1 - t := by
    have h1 := MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ))) hb_pos.le (unitCube n)
    rw [Module.finrank_fin_fun, volume_unitCube n] at h1
    have h2 : (volume (b • unitCube n)).toReal = (2 * b) ^ n := by
      rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hb_pos.le n),
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, mul_comm, ← mul_pow]
    rw [h2, show 2 * b = 1 - t by dsimp only [b]; ring, ← Real.rpow_natCast,
        ← Real.rpow_mul (sub_nonneg.mpr ht_lt1.le), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hvol_B2 : (volume (a • crossPolytope n)).toReal ^ (1 / (n : ℝ)) = t := by
    have h1 := MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ))) ha_pos.le (crossPolytope n)
    rw [Module.finrank_fin_fun, volume_crossPolytope n] at h1
    have h2 : (volume (a • crossPolytope n)).toReal = t ^ n := by
      rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha_pos.le n),
          ENNReal.toReal_ofReal (by positivity)]
      have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hpow : ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ n = (n.factorial : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnf.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      have ha2 : a ^ n * (2 : ℝ) ^ n = t ^ n * (n.factorial : ℝ) := by
        rw [← mul_pow, show a * 2 = t * (n.factorial : ℝ) ^ (1 / (n : ℝ)) by dsimp only [a]; ring,
            mul_pow, hpow]
      rw [← mul_div_assoc, ha2, mul_div_cancel_right₀ _ hnf.ne']
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hvol_le_Cn : (volume (u '' (b • unitCube n) + a • crossPolytope n)).toReal ≤ C ^ n := by
    rw [hvol_B1, hvol_B2, sub_add_cancel, mul_one] at hrbm_u
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hrbm_u hn_pos.le
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hn_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hsum_eq : u '' (b • unitCube n) + a • crossPolytope n =
      a • crossPolytope n + b • (U.toLin' '' unitCube n) := by
    rw [add_comm]
    congr 1
    have hu_eq : (u : (Fin n → ℝ) → (Fin n → ℝ)) = U.toLin' := by
      ext x i; simp [U]
    ext y; simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨U.toLin' x, ⟨x, hx, rfl⟩, by rw [← hu_eq, map_smul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨b • x, ⟨x, hx, rfl⟩, by rw [hu_eq, map_smul]⟩
  let v_raw : Fin n → (Fin n → ℝ) := fun j => (2 * b) • (U.mulVec (Pi.single j 1))
  let v_euc : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (v_raw j)
  let A_euc : Set (EuclideanSpace ℝ (Fin n)) := (WithLp.toLp 2) '' (a • crossPolytope n)
  have hvol_addSegs : volume (addSegs A_euc v_euc) = volume (u '' (b • unitCube n) + a • crossPolytope n) := by
    rw [hsum_eq, add_unitCube_eq_translate_addSegs U]
    set shift : Fin n → ℝ := -(∑ j : Fin n, b • (U.mulVec (Pi.single j 1)))
    have htr : volume ((fun x => shift + x) '' addSegs (a • crossPolytope n) v_raw) =
        volume (addSegs (a • crossPolytope n) v_raw) := by
      have himg : (fun x => shift + x) '' addSegs (a • crossPolytope n) v_raw =
          (fun x => (-shift) + x) ⁻¹' addSegs (a • crossPolytope n) v_raw := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hy; exact ⟨-shift + y, hy, by simp⟩
      rw [himg, MeasureTheory.measure_preimage_add volume (-shift)]
    rw [htr]
    have hmp := PiLp.volume_preserving_toLp (Fin n)
    have hA_comp : IsCompact (addSegs A_euc v_euc) :=
      addSegs_isCompact ((crossPolytope_isCompact n).smul a |>.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous) v_euc
    have hmeas : MeasurableSet (addSegs A_euc v_euc) := hA_comp.isClosed.measurableSet
    have hpre : (WithLp.toLp 2) ⁻¹' addSegs A_euc v_euc = addSegs (a • crossPolytope n) v_raw := by
      have hlin := addSegs_image_linear (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap (a • crossPolytope n) v_raw
      have h1 : addSegs A_euc v_euc = (WithLp.toLp 2) '' addSegs (a • crossPolytope n) v_raw := hlin.symm
      rw [h1]
      exact Set.preimage_image_eq _ (EuclideanSpace.equiv (Fin n) ℝ).symm.injective
    have h := hmp.measure_preimage hmeas.nullMeasurableSet
    rw [hpre] at h; exact h.symm
  set L : ENNReal := ENNReal.ofReal (a ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * t)))
  have hA_euc_comp : IsCompact A_euc :=
    ((crossPolytope_isCompact n).smul a).image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hextr := addSegs_volume_ge_gram_sum (k := k) L n n hkn.le A_euc hA_euc_comp v_euc
    (fun P hP => ortho_proj_crossPolytope_volume_lb hk1 hn1 ha_pos P hP)
  have hgram_eq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
      Real.sqrt (gramDet v_euc S) = (2 * b) ^ (n - k) * Real.sqrt (minorDet (Uᵀ * U) S) := fun S hS => by
    have hcard : S.card = n - k := (Finset.mem_powersetCard.mp hS).2
    have hmat : (Matrix.of fun (i j : S) => ⟪v_euc i.val, v_euc j.val⟫) =
        ((2 * b) ^ 2) • ((Uᵀ * U).submatrix (fun i : S => i.val) (fun i : S => i.val)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
        v_euc, v_raw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.mulVec, Pi.smul_apply, star_trivial, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    unfold gramDet minorDet
    rw [hmat, Matrix.det_smul, Fintype.card_coe, hcard, ← pow_mul, mul_comm 2 (n - k), pow_mul,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (by linarith) _)]
  have hprism_enn : ENNReal.ofReal (a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * t)) *
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), Real.sqrt (minorDet (Uᵀ * U) S))) ≤
      volume (u '' (b • unitCube n) + a • crossPolytope n) := by
    rw [← hvol_addSegs]
    refine le_trans ?_ hextr
    have hsum_enn : ENNReal.ofReal (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
        (2 * b) ^ (n - k) * Real.sqrt (minorDet (Uᵀ * U) S)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
          ENNReal.ofReal (Real.sqrt (gramDet v_euc S)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)]
      exact Finset.sum_congr rfl fun S hS => by rw [hgram_eq S hS]
    rw [← hsum_enn, ← Finset.mul_sum, ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
    dsimp only [L]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have hsum_fin : volume (u '' (b • unitCube n) + a • crossPolytope n) ≠ ⊤ := by
    have hcomp : IsCompact (u '' (b • unitCube n) + a • crossPolytope n) :=
      (hB1.1.image u.continuous_of_finiteDimensional).add hB2.1
    exact hcomp.measure_lt_top.ne
  have hprism_real := ENNReal.toReal_mono hsum_fin hprism_enn
  rw [ENNReal.toReal_ofReal (by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ha_pos.le k)
      (pow_nonneg (by linarith) _)) (by positivity)) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))] at hprism_real
  exact prism_to_asymptotic_exact hn1 hk1 hkn hC.1 hU_det hvol_le_Cn hprism_real

end ReverseBrunnMinkowskiLB
