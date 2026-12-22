module

public import ReverseBrunnMinkowskiLB.DisjointPrism
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.GaugeLaplace


open scoped BigOperators Matrix Pointwise RealInnerProductSpace
open Real Matrix Finset Set MeasureTheory

public section

namespace ReverseBrunnMinkowskiLB

@[expose] def seg01 {E : Type*} [SMul ℝ E] (v : E) : Set E :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, x = t • v}

@[expose] noncomputable def addSegs {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (A : Set E) {m : ℕ} (v : Fin m → E) : Set E :=
  {x | ∃ a ∈ A, ∃ t : Fin m → ℝ, (∀ j, t j ∈ Icc (0 : ℝ) 1) ∧ x = a + ∑ j : Fin m, t j • v j}

theorem add_unitCube_eq_translate_addSegs {n : ℕ} {a b : ℝ} (U : Matrix (Fin n) (Fin n) ℝ) :
    let v : Fin n → (Fin n → ℝ) := fun j => (2 * b) • (U.mulVec (Pi.single j 1))
    let shift : Fin n → ℝ := -(∑ j : Fin n, b • (U.mulVec (Pi.single j 1)))
    a • crossPolytope n + b • (U.toLin' '' unitCube n) =
      (fun x => shift + x) '' addSegs (a • crossPolytope n) v := by
  intro v shift
  ext y; constructor
  · rintro ⟨xa, hxa, xb, ⟨yc, ⟨xc, hxc, rfl⟩, rfl⟩, rfl⟩
    refine ⟨xa + ∑ j : Fin n, ((xc j + 1) / 2) • v j, ?_, ?_⟩
    · refine ⟨xa, hxa, fun j => (xc j + 1) / 2, fun j => ?_, rfl⟩
      have h := hxc j (Set.mem_univ j)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have hlin : U.toLin' xc = ∑ j : Fin n, xc j • (U.mulVec (Pi.single j 1)) := by
        have hxc_eq : xc = ∑ j : Fin n, xc j • (Pi.single j (1 : ℝ)) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hxc_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [map_smul]; rfl)
      ext i
      simp only [shift, v, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, ← Finset.sum_neg_distrib]
      change ∑ j, -(b * U.mulVec (Pi.single j 1) i) +
          (xa i + ∑ j, (xc j + 1) / 2 * (2 * b * U.mulVec (Pi.single j 1) i)) =
        xa i + b * (U.toLin' xc i)
      rw [hlin, Finset.sum_apply, Finset.mul_sum]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hadd : ∑ j : Fin n, -(b * U.mulVec (Pi.single j 1) i) +
          ∑ j : Fin n, (xc j + 1) / 2 * (2 * b * U.mulVec (Pi.single j 1) i) =
          ∑ j : Fin n, b * (xc j * U.mulVec (Pi.single j 1) i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      linarith [hadd]
  · rintro ⟨z, ⟨xa, hxa, t, ht, rfl⟩, rfl⟩
    refine ⟨xa, hxa, b • (U.toLin' (fun j => 2 * t j - 1)),
      ⟨U.toLin' (fun j => 2 * t j - 1), ⟨fun j => 2 * t j - 1,
        fun j _ => ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩, rfl⟩, rfl⟩, ?_⟩
    have hlin : U.toLin' (fun j => 2 * t j - 1) =
        ∑ j : Fin n, (2 * t j - 1) • (U.mulVec (Pi.single j 1)) := by
      have heq : (fun j : Fin n => 2 * t j - 1) =
          ∑ j : Fin n, (2 * t j - 1) • (Pi.single j (1 : ℝ)) := by
        ext i; simp [Pi.single_apply]
      conv_lhs => rw [heq]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => by rw [map_smul]; rfl)
    ext i
    simp only [shift, v, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, ← Finset.sum_neg_distrib]
    rw [hlin, Finset.sum_apply, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hadd : ∑ j : Fin n, -(b * U.mulVec (Pi.single j 1) i) +
        ∑ j : Fin n, t j * (2 * b * U.mulVec (Pi.single j 1) i) =
        ∑ j : Fin n, b * ((2 * t j - 1) * U.mulVec (Pi.single j 1) i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    change xa i + ∑ j : Fin n, b * ((2 * t j - 1) * U.mulVec (Pi.single j 1) i) =
      ∑ j : Fin n, -(b * U.mulVec (Pi.single j 1) i) +
        (xa i + ∑ j : Fin n, t j * (2 * b * U.mulVec (Pi.single j 1) i))
    linarith [hadd]

theorem volume_real_add_Icc_ge {S : Set ℝ} (hS : IsCompact S) (hne : S.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) :
    volume S + ENNReal.ofReal L ≤ volume (S + Icc (0 : ℝ) L) := by
  have hbdd : BddAbove S := hS.bddAbove
  set β : ℝ := sSup S
  have hβ_mem : β ∈ S := hS.isClosed.csSup_mem hne hbdd
  have hsub1 : S ⊆ S + Icc (0 : ℝ) L := fun s hs => ⟨s, hs, 0, ⟨le_rfl, hL⟩, by ring⟩
  have hsub2 : Ioc β (β + L) ⊆ S + Icc (0 : ℝ) L := fun t ht =>
    ⟨β, hβ_mem, t - β, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hdisj : Disjoint S (Ioc β (β + L)) := by
    rw [Set.disjoint_left]
    intro x hx hxt
    linarith [le_csSup hbdd hx, hxt.1]
  calc volume S + ENNReal.ofReal L
      = volume S + volume (Ioc β (β + L)) := by
        rw [Real.volume_Ioc]; simp [add_sub_cancel_left]
    _ = volume (S ∪ Ioc β (β + L)) := (measure_union hdisj measurableSet_Ioc).symm
    _ ≤ volume (S + Icc (0 : ℝ) L) := measure_mono (Set.union_subset hsub1 hsub2)

theorem measure_prod_add_vertical_ge {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E] [T2Space E] (μ : Measure E) [SFinite μ]
    {A : Set (E × ℝ)} (hA : IsCompact A) {L : ℝ} (hL : 0 ≤ L) :
    μ.prod volume A + ENNReal.ofReal L * μ (Prod.fst '' A) ≤
      μ.prod volume (A + ({0} : Set E) ×ˢ Icc (0 : ℝ) L) := by
  have hA_sum : IsCompact (A + ({0} : Set E) ×ˢ Icc (0 : ℝ) L) :=
    hA.add (isCompact_singleton.prod isCompact_Icc)
  have hA_meas : MeasurableSet A := hA.isClosed.measurableSet
  have hAs_meas : MeasurableSet (A + ({0} : Set E) ×ˢ Icc (0 : ℝ) L) := hA_sum.isClosed.measurableSet
  have hpi_meas : MeasurableSet (Prod.fst '' A) := (hA.image continuous_fst).isClosed.measurableSet
  rw [Measure.prod_apply hA_meas, Measure.prod_apply hAs_meas]
  have hind : ENNReal.ofReal L * μ (Prod.fst '' A) =
      ∫⁻ x : E, Set.indicator (Prod.fst '' A) (fun _ => ENNReal.ofReal L) x ∂μ := by
    rw [lintegral_indicator hpi_meas, lintegral_const, Measure.restrict_apply_univ]
  rw [hind, ← lintegral_add_left (measurable_measure_prodMk_left hA_meas)]
  refine lintegral_mono (fun x => ?_)
  set S : Set ℝ := Prod.mk x ⁻¹' A
  have hS_comp : IsCompact S :=
    (hA.image continuous_snd).of_isClosed_subset
      (hA.isClosed.preimage (continuous_const.prodMk continuous_id))
      (fun t ht => ⟨(x, t), ht, rfl⟩)
  have hfib_eq : Prod.mk x ⁻¹' (A + ({0} : Set E) ×ˢ Icc (0 : ℝ) L) = S + Icc (0 : ℝ) L := by
    ext t; constructor
    · rintro ⟨⟨x', s⟩, hxs, ⟨e, r⟩, ⟨he, hr⟩, heq⟩
      rw [Set.mem_singleton_iff] at he; subst he
      have hx' : x' = x := by simpa using congrArg Prod.fst heq
      have ht' : s + r = t := by simpa using congrArg Prod.snd heq
      subst hx'; exact ⟨s, hxs, r, hr, ht'⟩
    · rintro ⟨s, hs, r, hr, rfl⟩
      exact ⟨(x, s), hs, (0, r), ⟨rfl, hr⟩, by simp⟩
  rw [hfib_eq]
  by_cases hne : S.Nonempty
  · obtain ⟨t, ht⟩ := hne
    rw [Set.indicator_of_mem (⟨(x, t), ht, rfl⟩ : x ∈ Prod.fst '' A)]
    exact volume_real_add_Icc_ge hS_comp ⟨t, ht⟩ hL
  · have hnot : x ∉ Prod.fst '' A := by
      rintro ⟨⟨x', t⟩, hxt, hx'⟩; dsimp only at hx'; subst hx'; exact hne ⟨t, hxt⟩
    rw [Set.indicator_of_notMem hnot, add_zero]
    exact measure_mono (fun s hs => ⟨s, hs, 0, ⟨le_rfl, hL⟩, by ring⟩)

theorem exists_ortho_split_mp {d : ℕ} {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      (φ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ),
      b (Fin.last d) = (‖v‖⁻¹) • v ∧
      φ v = (0, ‖v‖) ∧
      (∀ x, (φ x).1 = WithLp.toLp 2 (fun i : Fin d => b.repr x i.castSucc)) ∧
      (∀ x, (φ x).2 = ⟪b (Fin.last d), x⟫) ∧
      MeasurePreserving φ volume (volume.prod volume) := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let eLast : EuclideanSpace ℝ (Fin (d + 1)) := (‖v‖⁻¹) • v
  have heLast_norm : ‖eLast‖ = 1 := by simp [eLast, norm_smul, hnv.ne']
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1))) (ι := Fin (d + 1))
    (s := ({Fin.last d} : Set (Fin (d + 1))))
    (v := fun _ => eLast)
    (by simp [finrank_euclideanSpace, Fintype.card_fin])
    (by
      rw [orthonormal_iff_ite]; intro i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      simp [heLast_norm])
  have hbLast : b (Fin.last d) = eLast := hb (Fin.last d) (Set.mem_singleton _)
  let splitLE : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun := fun f => (fun i => f i.castSucc, f (Fin.last d))
      invFun := fun p => Fin.snoc p.1 p.2
      map_add' := fun f g => by ext i <;> simp
      map_smul' := fun r f => by ext i <;> simp
      left_inv := fun f => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      right_inv := fun p => by ext i <;> simp }
  let φ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    b.repr.toLinearEquiv.trans <|
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toLinearEquiv.trans <|
      splitLE.trans <|
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ))
  have hφ_fst : ∀ x, (φ x).1 = WithLp.toLp 2 (fun i : Fin d => b.repr x i.castSucc) := fun _ => rfl
  have hφ_snd : ∀ x, (φ x).2 = ⟪b (Fin.last d), x⟫ := fun x => by
    change b.repr x (Fin.last d) = ⟪b (Fin.last d), x⟫
    exact b.repr_apply_apply x (Fin.last d)
  have hφ_v : φ v = (0, ‖v‖) := by
    have hv_eq : v = ‖v‖ • b (Fin.last d) := by
      rw [hbLast]; simp [eLast, smul_smul, hnv.ne']
    ext i
    · change b.repr v i.castSucc = 0
      rw [hv_eq, map_smul, b.repr_self]
      simp [Fin.castSucc_ne_last]
    · conv_lhs =>
        rw [hφ_snd, hv_eq, inner_smul_right, real_inner_self_eq_norm_sq,
            b.orthonormal.1 (Fin.last d)]
      simp
  have hmp1 : MeasurePreserving b.repr volume volume :=
    (b.repr.measurePreserving)
  have hmp2 : MeasurePreserving (EuclideanSpace.equiv (Fin (d + 1)) ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (d + 1))
  have hmp3 : MeasurePreserving splitLE volume (volume.prod volume) := by
    have hswap := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    have hps := MeasureTheory.Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin d → ℝ)))
    have hfun : (splitLE : (Fin (d + 1) → ℝ) → (Fin d → ℝ) × ℝ) =
        Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)) := by
      ext f i
      · exact congrArg f (congrFun Fin.succAbove_last i).symm
      · rfl
    rw [hfun]
    exact hps.comp hswap
  have hmp4 : MeasurePreserving
      (Prod.map (EuclideanSpace.equiv (Fin d) ℝ).symm id) (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_toLp (Fin d)).prod (MeasurePreserving.id (volume : Measure ℝ))
  refine ⟨b, φ, hbLast, hφ_v, hφ_fst, hφ_snd, ?_⟩
  exact hmp4.comp (hmp3.comp (hmp2.comp hmp1))

theorem volume_add_seg01_ge {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hA : IsCompact A)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      (φ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ),
      b (Fin.last d) = (‖v‖⁻¹) • v ∧
      φ v = (0, ‖v‖) ∧
      volume A + ENNReal.ofReal ‖v‖ * volume (Prod.fst '' (φ '' A)) ≤
        volume (A + seg01 v) := by
  obtain ⟨b, φ, hbLast, hφv, _, _, hmp⟩ := exists_ortho_split_mp hv
  have hcont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hφA : IsCompact (φ '' A) := hA.image hcont
  have hseg_eq : φ '' (A + seg01 v) = φ '' A + ({0} : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc (0 : ℝ) ‖v‖ := by
    ext p; constructor
    · rintro ⟨x, ⟨a, ha, s, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      refine ⟨φ a, ⟨a, ha, rfl⟩, (0, t * ‖v‖), ⟨rfl, ?_⟩, ?_⟩
      · exact ⟨mul_nonneg ht.1 (norm_nonneg v), mul_le_of_le_one_left (norm_nonneg v) ht.2⟩
      · rw [map_add, map_smul, hφv]; ext <;> simp
    · rintro ⟨pa, ⟨a, ha, rfl⟩, ⟨e, r⟩, ⟨he, hr⟩, rfl⟩
      rw [Set.mem_singleton_iff] at he; subst he
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨a + (r / ‖v‖) • v, ⟨a, ha, (r / ‖v‖) • v, ⟨r / ‖v‖, ⟨div_nonneg hr.1 hnv.le, (div_le_one hnv).mpr hr.2⟩, rfl⟩, rfl⟩, ?_⟩
      rw [map_add, map_smul, hφv]; ext <;> simp [div_mul_cancel₀ _ hnv.ne']
  have hmeas_eq : ∀ S : Set (EuclideanSpace ℝ (Fin (d + 1))),
      IsCompact S → (volume.prod volume) (φ '' S) = volume S := by
    intro S hS
    have hpre : φ ⁻¹' (φ '' S) = S := Set.preimage_image_eq S φ.injective
    have hm : MeasurableSet (φ '' S) := (hS.image hcont).isClosed.measurableSet
    rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre]
  have hseg_comp : IsCompact (seg01 v) := by
    have heq : seg01 v = (fun t : ℝ => t • v) '' Icc (0 : ℝ) 1 := by
      ext x; simp [seg01, eq_comm]
    rw [heq]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hstep := measure_prod_add_vertical_ge (volume : Measure (EuclideanSpace ℝ (Fin d))) hφA (norm_nonneg v)
  rw [hmeas_eq A hA, ← hseg_eq, hmeas_eq (A + seg01 v) (hA.add hseg_comp)] at hstep
  exact ⟨b, φ, hbLast, hφv, hstep⟩

theorem volume_add_seg01_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) : A + seg01 (0 : E) = A := by
  ext x; constructor
  · rintro ⟨a, ha, s, ⟨t, _, rfl⟩, rfl⟩; simp [ha]
  · intro hx; exact ⟨x, hx, 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by simp⟩

end ReverseBrunnMinkowskiLB
