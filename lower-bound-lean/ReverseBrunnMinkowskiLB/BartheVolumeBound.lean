module

public import ReverseBrunnMinkowskiLB.GaugeLaplace
public import ReverseBrunnMinkowskiLB.FrameEntropyBridge
public import ReverseBrunnMinkowskiLB.DisjointPrismGeom
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


open scoped BigOperators Matrix Pointwise RealInnerProductSpace
open Real Matrix Finset Set MeasureTheory

public section

namespace ReverseBrunnMinkowskiLB

private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (int_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]


private lemma projCrossPolytope_eq_image {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) :
    projCrossPolytope c u =
      (fun x : Fin n → ℝ => fun a : Fin k => ∑ i : Fin n, Real.sqrt (c i) * x i * u i a) ''
        crossPolytope n := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

lemma projCrossPolytope_isCompact {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) :
    IsCompact (projCrossPolytope c u) := by
  rw [projCrossPolytope_eq_image]
  refine (crossPolytope_isCompact n).image ?_
  refine continuous_pi fun a => cont_finset_sum Finset.univ fun i _ => ?_
  exact ((continuous_const.mul (continuous_apply i)).mul continuous_const)

lemma projCrossPolytope_convex {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) :
    Convex ℝ (projCrossPolytope c u) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x a => ∑ i : Fin n, Real.sqrt (c i) * x i * u i a
      map_add' := fun x y => by ext a; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  rw [projCrossPolytope_eq_image]
  exact (crossPolytope_convex n).linear_image L

private lemma projCrossPolytope_absorbs {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (y : Fin k → ℝ) :
    ∃ s : ℝ, 0 < s ∧ y ∈ s • projCrossPolytope c u := by
  let x : Fin n → ℝ := fun i => Real.sqrt (c i) * (y ⬝ᵥ u i)
  set s : ℝ := 1 + ∑ i : Fin n, |x i|
  have hs_pos : 0 < s := by
    have : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  refine ⟨s, hs_pos, fun a => ∑ i : Fin n, Real.sqrt (c i) * (x i / s) * u i a, ?_, ?_⟩
  · refine ⟨fun i => x i / s, ?_, rfl⟩
    have hsum : ∑ i : Fin n, |x i / s| = (∑ i : Fin n, |x i|) / s := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_div, abs_of_pos hs_pos, div_eq_mul_inv]
    rw [hsum, div_le_one hs_pos]
    dsimp only [s]; linarith
  · ext a
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hlin : ∑ i : Fin n, s * (Real.sqrt (c i) * (x i / s) * u i a) =
        ∑ i : Fin n, c i * (y ⬝ᵥ u i) * u i a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      have hsq : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt (hP.c_nonneg i)
      field_simp [hs_pos.ne']; rw [hsq]; ring
    rw [hlin]
    have hres := congr_fun (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M.mulVec y) hP.resolution) a
    simp only [Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hres
    rw [← hres]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : u i ⬝ᵥ y = y ⬝ᵥ u i := dotProduct_comm _ _
    rw [hcomm]; simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring

private lemma projCrossPolytope_smul_mono {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s • projCrossPolytope c u ⊆ t • projCrossPolytope c u := by
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hmem : (s / t) • z ∈ projCrossPolytope c u := by
    have h0 : (0 : Fin k → ℝ) ∈ projCrossPolytope c u := zero_mem_projCrossPolytope c u
    have hconv := projCrossPolytope_convex c u hz h0
      (div_nonneg hs.le ht.le) (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (by ring)
    simpa using hconv
  refine ⟨(s / t) • z, hmem, ?_⟩
  dsimp only; rw [smul_smul, mul_div_cancel₀ _ ht.ne']

private lemma gaugeK_lt_iff {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (y : Fin k → ℝ) (t : ℝ) :
    gaugeK (projCrossPolytope c u) y < t ↔ ∃ s : ℝ, 0 < s ∧ s < t ∧ y ∈ s • projCrossPolytope c u := by
  unfold gaugeK
  have hne : {s : ℝ | 0 < s ∧ y ∈ s • projCrossPolytope c u}.Nonempty :=
    let ⟨s, hs, hy⟩ := projCrossPolytope_absorbs hP y; ⟨s, hs, hy⟩
  have hbdd : BddBelow {s : ℝ | 0 < s ∧ y ∈ s • projCrossPolytope c u} := ⟨0, fun _ h => h.1.le⟩
  constructor
  · intro hlt
    obtain ⟨s, ⟨hs_pos, hy⟩, hs_lt⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact ⟨s, hs_pos, hs_lt, hy⟩
  · rintro ⟨s, hs_pos, hs_lt, hy⟩
    exact lt_of_le_of_lt (csInf_le hbdd ⟨hs_pos, hy⟩) hs_lt

private lemma gaugeK_measurable {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) :
    Measurable (gaugeK (projCrossPolytope c u)) := by
  refine measurable_of_Iio fun t => ?_
  have heq : gaugeK (projCrossPolytope c u) ⁻¹' Iio t =
      ⋃ q : {q : ℚ // 0 < q ∧ (q : ℝ) < t}, (q.val : ℝ) • projCrossPolytope c u := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iio, gaugeK_lt_iff hP, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs_pos, hs_lt, hy⟩
      obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hs_lt
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast (lt_trans hs_pos hsq)
      exact ⟨⟨q, hq_pos, hqt⟩, projCrossPolytope_smul_mono hs_pos hsq.le hy⟩
    · rintro ⟨⟨q, hq_pos, hqt⟩, hy⟩
      exact ⟨(q : ℝ), by exact_mod_cast hq_pos, hqt, hy⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  exact ((projCrossPolytope_isCompact c u).smul (q.val : ℝ)).isClosed.measurableSet


private lemma lintegral_exp_neg_Ioi (a : ℝ) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-t)) = ENNReal.ofReal (Real.exp (-a)) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi a) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a |>.congr_fun (fun t _ => by simp) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)]
  congr 1
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ => -Real.exp (-t)) (f' := fun t : ℝ => Real.exp (-t)) (a := a) (m := 0)
    (fun t _ => ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring))
    hint
    (by
      have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
      simpa using h0.neg)
  rw [hftc]; ring

private lemma volume_projCrossPolytope_laplace_ge {k n : ℕ}
    {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)} (hP : IsParsevalFrame c u) :
    ∫⁻ y : Fin k → ℝ, ENNReal.ofReal (Real.exp (-gaugeK (projCrossPolytope c u) y)) ≤
      ENNReal.ofReal (k.factorial : ℝ) * volume (projCrossPolytope c u) := by
  set K := projCrossPolytope c u
  have hg_m : Measurable (gaugeK K) := gaugeK_measurable hP
  have hpt : ∀ y : Fin k → ℝ,
      ENNReal.ofReal (Real.exp (-gaugeK K y)) =
        ∫⁻ t in Ioi (0 : ℝ), Set.indicator {t : ℝ | gaugeK K y < t}
          (fun t => ENNReal.ofReal (Real.exp (-t))) t := fun y => by
    have hnn : 0 ≤ gaugeK K y := gaugeK_nonneg K y
    have hms : MeasurableSet {t : ℝ | gaugeK K y < t} := measurableSet_Ioi
    rw [lintegral_indicator hms, Measure.restrict_restrict hms]
    have hinter : {t : ℝ | gaugeK K y < t} ∩ Ioi (0 : ℝ) = Ioi (gaugeK K y) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt hnn h⟩⟩
    rw [hinter, lintegral_exp_neg_Ioi]
  simp_rw [hpt]
  have hmeas_2 : Measurable (Function.uncurry fun (y : Fin k → ℝ) (t : ℝ) =>
      Set.indicator {t : ℝ | gaugeK K y < t} (fun t => ENNReal.ofReal (Real.exp (-t))) t) := by
    have hset : MeasurableSet {p : (Fin k → ℝ) × ℝ | gaugeK K p.1 < p.2} :=
      measurableSet_lt (hg_m.comp measurable_fst) measurable_snd
    have hfun : (Function.uncurry fun (y : Fin k → ℝ) (t : ℝ) =>
        Set.indicator {t : ℝ | gaugeK K y < t} (fun t => ENNReal.ofReal (Real.exp (-t))) t) =
        Set.indicator {p : (Fin k → ℝ) × ℝ | gaugeK K p.1 < p.2}
          (fun p => ENNReal.ofReal (Real.exp (-p.2))) := by
      ext ⟨y, t⟩; by_cases h : gaugeK K y < t <;> simp [h]
    rw [hfun]
    exact (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_snd)).indicator hset
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_2.aemeasurable]
  have hinner : ∀ t : ℝ, 0 < t →
      (∫⁻ y : Fin k → ℝ, Set.indicator {t : ℝ | gaugeK K y < t}
          (fun t => ENNReal.ofReal (Real.exp (-t))) t) ≤
        ENNReal.ofReal (t ^ k * Real.exp (-t)) * volume K := fun t ht => by
    have hset_eq : (fun y : Fin k → ℝ => Set.indicator {t : ℝ | gaugeK K y < t}
          (fun t => ENNReal.ofReal (Real.exp (-t))) t) =
        Set.indicator {y : Fin k → ℝ | gaugeK K y < t} (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
      ext y; by_cases h : gaugeK K y < t <;> simp [h]
    rw [hset_eq, lintegral_indicator (measurableSet_lt hg_m measurable_const),
        lintegral_const, Measure.restrict_apply_univ]
    have hsub : {y : Fin k → ℝ | gaugeK K y < t} ⊆ t • K := fun y hy => by
      obtain ⟨s, hs_pos, hs_lt, hys⟩ := (gaugeK_lt_iff hP y t).mp hy
      exact projCrossPolytope_smul_mono hs_pos hs_lt.le hys
    have hvol_smul : volume (t • K) = ENNReal.ofReal (t ^ k) * volume K := by
      have h := MeasureTheory.Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ))) ht.le K
      simpa [Module.finrank_fin_fun] using h
    calc ENNReal.ofReal (Real.exp (-t)) * volume {y : Fin k → ℝ | gaugeK K y < t}
        ≤ ENNReal.ofReal (Real.exp (-t)) * volume (t • K) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-t)) * (ENNReal.ofReal (t ^ k) * volume K) := by rw [hvol_smul]
      _ = (ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (t ^ k)) * volume K := by rw [mul_assoc]
      _ = ENNReal.ofReal (t ^ k * Real.exp (-t)) * volume K := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-t))]
  have hle_t : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Fin k → ℝ,
      Set.indicator {t : ℝ | gaugeK K y < t} (fun t => ENNReal.ofReal (Real.exp (-t))) t) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k * Real.exp (-t)) * volume K := by
    refine setLIntegral_mono_ae ?_ ?_
    · exact ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const k).mul
        (Real.continuous_exp.comp continuous_neg).measurable)).mul_const _).aemeasurable
    · exact Filter.Eventually.of_forall fun t ht => hinner t ht
  refine hle_t.trans ?_
  have hm_f : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ k * Real.exp (-t))) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).measurable
  rw [lintegral_mul_const _ hm_f]
  have hgam_int : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) volume := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
    dsimp only; rw [this, Real.rpow_natCast, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal hgam_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg ht.le k) (Real.exp_pos _).le),
      gamma_integral_nat k]


private lemma phiDet_scale_invariant {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) {α : ℝ} (hα : 0 < α) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    phiDet c u (fun i => α * s i) = phiDet c u s := by
  unfold phiDet
  have hM_eq : frameMat c u (fun i => α * s i) = α • frameMat c u s := by
    unfold frameMat
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]; congr 1; ring
  have hdet_pos : 0 < (frameMat c u s).det := (frameMat_posDef hP hs).det_pos
  rw [hM_eq, Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_pos hα k).ne' hdet_pos.ne', Real.log_pow]
  have hsum : ∑ i : Fin n, c i * Real.log (α * s i) =
      (k : ℝ) * Real.log α + ∑ i : Fin n, c i * Real.log (s i) := by
    have hterm : ∀ i : Fin n, c i * Real.log (α * s i) = c i * Real.log α + c i * Real.log (s i) := fun i => by
      rw [Real.log_mul hα.ne' (hs i).ne', mul_add]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, parseval_frame_weight_sum hP]
  rw [hsum]; ring

lemma gaussPdfK_eq_prod (k : ℕ) (z : Fin k → ℝ) :
    gaussPdfK k z = ∏ a : Fin k, stdGaussPdf (z a) := by
  unfold gaussPdfK stdGaussPdf
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1; congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

lemma gaussPdfK_pos (k : ℕ) (z : Fin k → ℝ) : 0 < gaussPdfK k z := by
  rw [gaussPdfK_eq_prod]
  exact Finset.prod_pos fun a _ => stdGaussPdf_pos (z a)

lemma gaussPdfK_continuous (k : ℕ) : Continuous (gaussPdfK k) := by
  have heq : gaussPdfK k = fun z => ∏ a : Fin k, stdGaussPdf (z a) := funext (gaussPdfK_eq_prod k)
  rw [heq]
  exact cont_finset_prod Finset.univ fun a _ => stdGaussPdf_continuous.comp (continuous_apply a)

lemma integrable_gaussPdfK (k : ℕ) : Integrable (gaussPdfK k) := by
  induction k with
  | zero =>
    have heq : gaussPdfK 0 = fun _ => (1 : ℝ) := by ext z; simp [gaussPdfK]
    rw [heq]; exact integrable_const 1
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => stdGaussPdf p.1 * gaussPdfK m p.2) volume := by
      rw [Measure.volume_eq_prod]; exact integrable_stdGaussPdf.mul_prod ih
    have h1 : Integrable ((fun p : ℝ × (Fin m → ℝ) => stdGaussPdf p.1 * gaussPdfK m p.2) ∘ e) volume :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply, e]
    rw [gaussPdfK_eq_prod (m + 1), Fin.prod_univ_succ, gaussPdfK_eq_prod m]; rfl

lemma integral_gaussPdfK (k : ℕ) : ∫ z : Fin k → ℝ, gaussPdfK k z = 1 := by
  induction k with
  | zero =>
    have heq : gaussPdfK 0 = fun _ => (1 : ℝ) := by ext z; simp [gaussPdfK]
    have heqU : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    have hv : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := by
      rw [heqU, MeasureTheory.volume_pi_pi]; simp
    rw [heq, integral_const, Measure.real, hv, ENNReal.toReal_one, one_smul]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hfun : ∀ z : Fin (m + 1) → ℝ,
        gaussPdfK (m + 1) z =
          (fun p : ℝ × (Fin m → ℝ) => stdGaussPdf p.1 * gaussPdfK m p.2) (e z) := fun z => by
      dsimp only [e]; rw [gaussPdfK_eq_prod, Fin.prod_univ_succ, gaussPdfK_eq_prod]; rfl
    have hstep := hmp.integral_comp e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) => stdGaussPdf p.1 * gaussPdfK m p.2)
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun), hstep,
        Measure.volume_eq_prod, integral_prod_mul, integral_stdGaussPdf, ih, mul_one]

private lemma integral_gaussPdfK_pair {k : ℕ} (hk : 1 ≤ k)
    {u₁ u₂ : Fin k → ℝ} (hu₁ : ∑ a : Fin k, u₁ a ^ 2 = 1) (hu₂ : ∑ a : Fin k, u₂ a ^ 2 = 1)
    {F : ℝ → ℝ → ℝ} (hF_cont : Continuous (Function.uncurry F))
    {M : ℝ} (hF_bd : ∀ x y, |F x y| ≤ M) :
    let ρ := u₁ ⬝ᵥ u₂
    let s := Real.sqrt (1 - ρ ^ 2)
    ∫ z : Fin k → ℝ, gaussPdfK k z * F (z ⬝ᵥ u₁) (z ⬝ᵥ u₂) =
      ∫ x : ℝ, (∫ y : ℝ, F x (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x := by
  intro ρ s
  have hρ_sq : ρ ^ 2 ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u₁ u₂
    rw [hu₁, hu₂, mul_one] at hcs; exact hcs
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hF_bd 0 0)
  let e1 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u₁
  let e2 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 u₂
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [Real.norm_eq_abs, sq_abs] using hu₁
  have he2_norm : ‖e2‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [Real.norm_eq_abs, sq_abs] using hu₂
  have hinner12 : ⟪e1, e2⟫ = ρ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, e1, e2, ρ]
    exact dotProduct_comm u₂ u₁
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  ·
    have hu1_sq : u₁ 0 ^ 2 = 1 := by simpa using hu₁
    have hu2_sq : u₂ 0 ^ 2 = 1 := by simpa using hu₂
    have hρ_eq : ρ = u₁ 0 * u₂ 0 := by simp [ρ, dotProduct]
    have hs0 : s = 0 := by
      dsimp only [s]; rw [hρ_eq, mul_pow, hu1_sq, hu2_sq, mul_one, sub_self, Real.sqrt_zero]
    have hu2_eq : u₂ 0 = ρ * u₁ 0 := by
      rw [hρ_eq]
      calc u₂ 0 = 1 * u₂ 0 := (one_mul _).symm
        _ = u₁ 0 ^ 2 * u₂ 0 := by rw [hu1_sq]
        _ = u₁ 0 * u₂ 0 * u₁ 0 := by ring
    have heq_rhs : (∫ x : ℝ, (∫ y : ℝ, F x (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) =
        ∫ x : ℝ, F x (ρ * x) * stdGaussPdf x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      rw [hs0]; simp [integral_const_mul, integral_stdGaussPdf]
    rw [heq_rhs]
    let e0 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp0 : MeasurePreserving e0 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hfun : ∀ z : Fin 1 → ℝ, gaussPdfK 1 z * F (z ⬝ᵥ u₁) (z ⬝ᵥ u₂) =
        (fun x : ℝ => stdGaussPdf x * F (x * u₁ 0) (ρ * (x * u₁ 0))) (e0 z) := fun z => by
      have h0 : (default : Fin 1) = 0 := rfl
      simp only [e0, MeasurableEquiv.funUnique_apply, h0, gaussPdfK_eq_prod, Fin.prod_univ_one, dotProduct,
        Fin.sum_univ_one, hu2_eq]
      congr 2; ring
    have hstep0 := hmp0.integral_comp e0.measurableEmbedding
      (fun x : ℝ => stdGaussPdf x * F (x * u₁ 0) (ρ * (x * u₁ 0)))
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun), hstep0]
    rcases sq_eq_one_iff.mp hu1_sq with h1 | hm1
    · simp only [h1, mul_one]; refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    · have hneg := MeasureTheory.integral_neg_eq_self (fun x : ℝ => stdGaussPdf x * F (x * (-1)) (ρ * (x * (-1)))) volume
      rw [hm1, ← hneg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [stdGaussPdf_neg, neg_mul_neg, mul_one]; ring
  ·
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
    let i0 : Fin (d + 2) := ⟨0, by omega⟩
    let i1 : Fin (d + 2) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    have hex_b : ∃ b : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))),
        b i0 = e1 ∧ e2 = ρ • b i0 + s • b i1 := by
      by_cases hs0 : s = 0
      · have hρ_sq1 : ρ ^ 2 = 1 := by nlinarith [hs_sq, hs0]
        have hdiff0 : ‖e2 - ρ • e1‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he1_norm, he2_norm,
              inner_smul_right, real_inner_comm, hinner12, mul_one, sq_abs]
          nlinarith [hρ_sq1]
        have he2_eq : e2 = ρ • e1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
        obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
          (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 2))) (ι := Fin (d + 2))
          (s := ({i0} : Set (Fin (d + 2)))) (v := fun _ => e1)
          (by simp [finrank_euclideanSpace, Fintype.card_fin])
          (by rw [orthonormal_iff_ite]; intro a b'; have := Subsingleton.elim a b'; subst this; simp [he1_norm])
        have hb0 : b i0 = e1 := hb i0 (Set.mem_singleton _)
        exact ⟨b, hb0, by rw [hb0, hs0, zero_smul, add_zero, he2_eq]⟩
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        let f2 : EuclideanSpace ℝ (Fin (d + 2)) := s⁻¹ • (e2 - ρ • e1)
        have hdiff_sq : ‖e2 - ρ • e1‖ ^ 2 = s ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he1_norm, he2_norm,
              inner_smul_right, real_inner_comm, hinner12, mul_one, sq_abs]
          linarith [hs_sq]
        have hf2_norm : ‖f2‖ = 1 := by
          simp only [f2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
          have : ‖e2 - ρ • e1‖ = s := by
            rw [← Real.sqrt_sq (norm_nonneg _), hdiff_sq, Real.sqrt_sq hs_pos.le]
          rw [this, inv_mul_cancel₀ hs_pos.ne']
        have horth : ⟪e1, f2⟫ = 0 := by
          simp only [f2, inner_smul_right, inner_sub_right, hinner12, real_inner_self_eq_norm_sq, he1_norm]
          ring
        let S : Set (Fin (d + 2)) := {i0, i1}
        let vS : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2)) := fun x => if x = i0 then e1 else f2
        obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
          (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 2))) (ι := Fin (d + 2))
          (s := S) (v := vS)
          (by simp [finrank_euclideanSpace, Fintype.card_fin])
          (by
            rw [orthonormal_iff_ite]; intro x y
            simp only [Set.domRestrict_apply, vS]
            by_cases hx : x.val = i0 <;> by_cases hy : y.val = i0
            · have hxy : x = y := Subtype.ext (hx.trans hy.symm)
              subst hxy; simp [hx, he1_norm]
            · have hne : x ≠ y := fun h => hy (by rw [← h]; exact hx)
              simp [hx, hy, hne, horth]
            · have hne : x ≠ y := fun h => hx (by rw [h]; exact hy)
              simp [hx, hy, hne, real_inner_comm, horth]
            · have hx1 : x.val = i1 := (x.property).resolve_left hx
              have hy1 : y.val = i1 := (y.property).resolve_left hy
              have hxy : x = y := Subtype.ext (hx1.trans hy1.symm)
              subst hxy; simp [hx, hf2_norm])
        have hb0 : b i0 = e1 := by simpa [vS] using hb i0 (Or.inl rfl)
        have hb1 : b i1 = f2 := by simpa [vS, hi01.symm] using hb i1 (Or.inr rfl)
        refine ⟨b, hb0, ?_⟩
        rw [hb0, hb1]; dsimp only [f2]
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
    obtain ⟨b, hb0, hb1⟩ := hex_b
    let eLp := (EuclideanSpace.equiv (Fin (d + 2)) ℝ).symm.toLinearEquiv
    let ψL : (Fin (d + 2) → ℝ) ≃ₗ[ℝ] (Fin (d + 2) → ℝ) :=
      eLp.trans (b.repr.toLinearEquiv.trans (EuclideanSpace.equiv (Fin (d + 2)) ℝ).toLinearEquiv)
    let ψ : (Fin (d + 2) → ℝ) ≃ᵐ (Fin (d + 2) → ℝ) := ψL.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hmp_ψ : MeasurePreserving ψ volume volume :=
      (PiLp.volume_preserving_ofLp (Fin (d + 2))).comp
        (b.repr.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin (d + 2))))
    have hnorm_ψ : ∀ z : Fin (d + 2) → ℝ, ∑ a : Fin (d + 2), (ψ z a) ^ 2 = ∑ a : Fin (d + 2), z a ^ 2 := fun z => by
      have h1 : ‖b.repr (WithLp.toLp 2 z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by rw [b.repr.norm_map]
      simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.norm_eq_abs, sq_abs] at h1
      exact h1
    have hdot1 : ∀ z : Fin (d + 2) → ℝ, z ⬝ᵥ u₁ = ψ z i0 := fun z => by
      have h := b.repr_apply_apply (WithLp.toLp 2 z) i0
      rw [hb0] at h
      change z ⬝ᵥ u₁ = b.repr (WithLp.toLp 2 z) i0
      rw [h]; simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, e1]
    have hdot2 : ∀ z : Fin (d + 2) → ℝ, z ⬝ᵥ u₂ = ρ * ψ z i0 + s * ψ z i1 := fun z => by
      have h0 := b.repr_apply_apply (WithLp.toLp 2 z) i0
      have h1 := b.repr_apply_apply (WithLp.toLp 2 z) i1
      have hin : ⟪e2, WithLp.toLp 2 z⟫ = ρ * ⟪b i0, WithLp.toLp 2 z⟫ + s * ⟪b i1, WithLp.toLp 2 z⟫ := by
        rw [hb1, inner_add_left, inner_smul_left, inner_smul_left]; simp
      have hL : ⟪e2, WithLp.toLp 2 z⟫ = z ⬝ᵥ u₂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, e2]
      rw [← hL, hin, ← h0, ← h1]; rfl
    have hfun_ψ : ∀ z : Fin (d + 2) → ℝ,
        gaussPdfK (d + 2) z * F (z ⬝ᵥ u₁) (z ⬝ᵥ u₂) =
          (fun w : Fin (d + 2) → ℝ => gaussPdfK (d + 2) w * F (w i0) (ρ * w i0 + s * w i1)) (ψ z) := fun z => by
      dsimp only; rw [hdot1, hdot2]
      congr 1; unfold gaussPdfK; rw [hnorm_ψ]
    have hstep_ψ := hmp_ψ.integral_comp ψ.measurableEmbedding
      (fun w : Fin (d + 2) → ℝ => gaussPdfK (d + 2) w * F (w i0) (ρ * w i0 + s * w i1))
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun_ψ), hstep_ψ]
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (0 : Fin (d + 2))
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have hmpA := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (0 : Fin (d + 2))
    have hmpB := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have hpeelA : ∀ w : Fin (d + 2) → ℝ,
        gaussPdfK (d + 2) w * F (w i0) (ρ * w i0 + s * w i1) =
          (fun p : ℝ × (Fin (d + 1) → ℝ) =>
            stdGaussPdf p.1 * (gaussPdfK (d + 1) p.2 * F p.1 (ρ * p.1 + s * p.2 0))) (eA w) := fun w => by
      dsimp only [eA]
      rw [gaussPdfK_eq_prod (d + 2), Fin.prod_univ_succ, gaussPdfK_eq_prod (d + 1)]
      have he1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0 w).1 = w 0 := rfl
      have he2 : ∀ j : Fin (d + 1), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0 w).2 j = w j.succ :=
        fun _ => rfl
      have h0 : i0 = 0 := rfl
      have h1 : i1 = Fin.succ (0 : Fin (d + 1)) := rfl
      simp_rw [he1, he2]; rw [h0, h1]; ring
    have hstepA := hmpA.integral_comp eA.measurableEmbedding
      (fun p : ℝ × (Fin (d + 1) → ℝ) =>
        stdGaussPdf p.1 * (gaussPdfK (d + 1) p.2 * F p.1 (ρ * p.1 + s * p.2 0)))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpeelA), hstepA, Measure.volume_eq_prod]
    have hint_A : Integrable (fun p : ℝ × (Fin (d + 1) → ℝ) =>
        stdGaussPdf p.1 * (gaussPdfK (d + 1) p.2 * F p.1 (ρ * p.1 + s * p.2 0))) (volume.prod volume) := by
      have hprod : Integrable (fun p : ℝ × (Fin (d + 1) → ℝ) => M * (stdGaussPdf p.1 * gaussPdfK (d + 1) p.2))
          (volume.prod volume) := (integrable_stdGaussPdf.mul_prod (integrable_gaussPdfK (d + 1))).const_mul M
      refine hprod.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
      · exact ((stdGaussPdf_continuous.comp continuous_fst).mul
          ((gaussPdfK_continuous (d + 1) |>.comp continuous_snd).mul
            (hF_cont.comp (continuous_fst.prodMk
              ((continuous_const.mul continuous_fst).add
                (continuous_const.mul ((continuous_apply 0).comp continuous_snd))))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos _), abs_of_pos (gaussPdfK_pos _ _)]
        have h1 := mul_le_mul_of_nonneg_left (hF_bd p.1 (ρ * p.1 + s * p.2 0))
          (mul_nonneg (stdGaussPdf_pos p.1).le (gaussPdfK_pos (d + 1) p.2).le)
        linarith only [h1, show stdGaussPdf p.1 * (gaussPdfK (d + 1) p.2 * |F p.1 (ρ * p.1 + s * p.2 0)|) =
          stdGaussPdf p.1 * gaussPdfK (d + 1) p.2 * |F p.1 (ρ * p.1 + s * p.2 0)| by ring,
          show M * (stdGaussPdf p.1 * gaussPdfK (d + 1) p.2) =
          stdGaussPdf p.1 * gaussPdfK (d + 1) p.2 * M by ring]
    rw [MeasureTheory.integral_prod _ hint_A]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [integral_const_mul, mul_comm (stdGaussPdf x)]
    congr 1
    have hpeelB : ∀ v : Fin (d + 1) → ℝ,
        gaussPdfK (d + 1) v * F x (ρ * x + s * v 0) =
          (fun q : ℝ × (Fin d → ℝ) => (F x (ρ * x + s * q.1) * stdGaussPdf q.1) * gaussPdfK d q.2) (eB v) := fun v => by
      dsimp only [eB]
      rw [gaussPdfK_eq_prod (d + 1), Fin.prod_univ_succ, gaussPdfK_eq_prod d]
      have he1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 v).1 = v 0 := rfl
      have he2 : ∀ j : Fin d, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 v).2 j = v j.succ :=
        fun _ => rfl
      simp_rw [he1, he2]; ring
    have hstepB := hmpB.integral_comp eB.measurableEmbedding
      (fun q : ℝ × (Fin d → ℝ) => (F x (ρ * x + s * q.1) * stdGaussPdf q.1) * gaussPdfK d q.2)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpeelB), hstepB, Measure.volume_eq_prod,
        integral_prod_mul (f := fun y : ℝ => F x (ρ * x + s * y) * stdGaussPdf y) (g := gaussPdfK d),
        integral_gaussPdfK d, mul_one]


theorem projCrossPolytope_volume_lb {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (hc : ∀ i, 0 < c i) :
    ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ)))) ≤
      (volume (projCrossPolytope c u)).toReal := by
  set K := projCrossPolytope c u
  have hK_fin : volume K ≠ ⊤ := (projCrossPolytope_isCompact c u).measure_lt_top.ne
  have hcov : ∫⁻ z : Fin k → ℝ,
      ENNReal.ofReal ((2 : ℝ) ^ k * (∏ i : Fin n, (c i) ^ (c i / 2)) * gaussPdfK k z *
        Real.exp (phiDet c u (fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i)))) ≤
      ENNReal.ofReal (k.factorial : ℝ) * volume K := by
    have h1 := volume_projCrossPolytope_laplace_ge hP
    have h2 : ∫⁻ y in barthePsi c u '' univ, ENNReal.ofReal (Real.exp (-gaugeK K y)) ≤
        ∫⁻ y : Fin k → ℝ, ENNReal.ofReal (Real.exp (-gaugeK K y)) := setLIntegral_le_lintegral _ _
    have h3 : ∫⁻ y in barthePsi c u '' univ, ENNReal.ofReal (Real.exp (-gaugeK K y)) =
        ∫⁻ z : Fin k → ℝ,
          ENNReal.ofReal |((frameMat c u (fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i))).toLin'.toContinuousLinearMap).det| *
            ENNReal.ofReal (Real.exp (-gaugeK K (barthePsi c u z))) := by
      rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
          (volume : Measure (Fin k → ℝ)) MeasurableSet.univ
          (fun z _ => (hasFDerivAt_barthePsi c u z).hasFDerivWithinAt)
          (bartheMap_injective hP hc).injOn
          (fun y => ENNReal.ofReal (Real.exp (-gaugeK K y))), Measure.restrict_univ]
    have h4 : ∫⁻ z : Fin k → ℝ,
        ENNReal.ofReal ((2 : ℝ) ^ k * (∏ i : Fin n, (c i) ^ (c i / 2)) * gaussPdfK k z *
          Real.exp (phiDet c u (fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i)))) ≤
        ∫⁻ z : Fin k → ℝ,
          ENNReal.ofReal |((frameMat c u (fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i))).toLin'.toContinuousLinearMap).det| *
            ENNReal.ofReal (Real.exp (-gaugeK K (barthePsi c u z))) := by
      refine lintegral_mono fun z => ?_
      rw [← barthe_integrand_identity hP hc z]
      set b : Fin n → ℝ := fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i)
      have hdet_pos : 0 < (frameMat c u b).det :=
        (frameMat_posDef hP (fun i => mul_pos (Real.sqrt_pos.mpr (hc i)) (invMills_pos _))).det_pos
      have hdet_eq : ((frameMat c u b).toLin'.toContinuousLinearMap).det = (frameMat c u b).det := by
        rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
      rw [hdet_eq, abs_of_pos hdet_pos, ← ENNReal.ofReal_mul hdet_pos.le, mul_comm (frameMat c u b).det]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hdet_pos.le)
      exact Real.exp_le_exp.mpr (neg_le_neg (gaugeK_barthePsi_le hc z))
    exact h4.trans (h3.symm.trans_le (h2.trans h1))
  let ψ : (Fin k → ℝ) → ℝ := fun z =>
    phiDet c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))
  have hclamp_pt : ∀ z : Fin k → ℝ,
      ψ z ≤ phiDet c u (fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i)) := fun z => by
    have hα : 0 < (Real.sqrt (2 / Real.pi))⁻¹ := by positivity
    have hs_pos : ∀ i, 0 < Real.sqrt (c i) * invMills (z ⬝ᵥ u i) := fun i =>
      mul_pos (Real.sqrt_pos.mpr (hc i)) (invMills_pos _)
    rw [← phiDet_scale_invariant hP hα hs_pos]
    have hnorm_eq : (fun i : Fin n => (Real.sqrt (2 / Real.pi))⁻¹ * (Real.sqrt (c i) * invMills (z ⬝ᵥ u i))) =
        fun i => Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i) := by
      ext i; unfold invMillsNorm; ring
    rw [hnorm_eq]
    have hcl := phiDet_clamp_le hP (A := 3 / 5) (B := 2) (by norm_num) (by norm_num)
      (fun i => mul_pos (Real.sqrt_pos.mpr (hc i)) (invMillsNorm_pos (z ⬝ᵥ u i)))
    have hexp_eq : (fun i : Fin n => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i))) =
        fun i => min (max (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5)) 2 := by
      ext i; unfold b4Clamped
      have hpos1 : 0 < Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i) :=
        mul_pos (Real.sqrt_pos.mpr (hc i)) (invMillsNorm_pos _)
      have hlog_eq : Real.log (invMillsNorm (z ⬝ᵥ u i)) + Real.log (c i) / 2 =
          Real.log (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) := by
        rw [Real.log_mul (Real.sqrt_pos.mpr (hc i)).ne' (invMillsNorm_pos _).ne', Real.log_sqrt (hc i).le]; ring
      rw [hlog_eq]
      have hmax_log : max (Real.log (3 / 5)) (Real.log (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i))) =
          Real.log (max (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5)) := by
        rcases le_total (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5) with hle | hle
        · rw [max_eq_right hle, max_eq_left (Real.log_le_log hpos1 hle)]
        · rw [max_eq_left hle, max_eq_right (Real.log_le_log (by norm_num) hle)]
      rw [hmax_log]
      have hmax_pos : 0 < max (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5) :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hmin_log : min (Real.log 2) (Real.log (max (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5))) =
          Real.log (min (max (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5)) 2) := by
        rcases le_total (max (Real.sqrt (c i) * invMillsNorm (z ⬝ᵥ u i)) (3 / 5)) 2 with hle | hle
        · rw [min_eq_left hle, min_eq_right (Real.log_le_log hmax_pos hle)]
        · rw [min_eq_right hle, min_eq_left (Real.log_le_log (by norm_num) hle)]
      rw [hmin_log, Real.exp_log (lt_min hmax_pos (by norm_num))]
    dsimp only [ψ]; rw [hexp_eq]; exact hcl
  have hb4_lo : ∀ i x, Real.log (3 / 5) ≤ b4Clamped (c i) x := fun i x => by
    unfold b4Clamped
    exact le_min (Real.log_le_log (by norm_num) (by norm_num)) (le_max_left _ _)
  have hb4_hi : ∀ i x, b4Clamped (c i) x ≤ Real.log 2 := fun i x => by
    unfold b4Clamped; exact min_le_left _ _
  have hL_pos : (0 : ℝ) < Real.log (10 / 3) := Real.log_pos (by norm_num)
  have hlog_add : Real.log (3 / 5) + Real.log (10 / 3) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hψ_ge_pair : ∀ z : Fin k → ℝ,
      c2pt (Real.log (10 / 3)) * (1 / 2) *
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 *
          (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2 ≤ ψ z := fun z =>
    phiDet_ge_c2pt_pair_sum hP hL_pos
      (fun i => ⟨hb4_lo i _, by linarith [hb4_hi i (z ⬝ᵥ u i), hlog_add]⟩)
  have hc2_nn : 0 ≤ c2pt (Real.log (10 / 3)) := by
    unfold c2pt; exact div_nonneg (by linarith [Real.add_one_le_exp (-Real.log (10 / 3))]) (sq_nonneg _)
  have hψ_nn : ∀ z : Fin k → ℝ, 0 ≤ ψ z := fun z =>
    le_trans (mul_nonneg (mul_nonneg hc2_nn (by norm_num))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hc i).le (hc j).le) (sq_nonneg _)) (sq_nonneg _)))
      (hψ_ge_pair z)
  have hψ_ub : ∀ z : Fin k → ℝ, ψ z ≤ (k : ℝ) * Real.log (10 / 3) := fun z => by
    dsimp only [ψ]; unfold phiDet
    have hM_le : (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det ≤ (2 : ℝ) ^ k := by
      have hpos : (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).PosDef :=
        frameMat_posDef hP fun i => Real.exp_pos _
      have hraise : ∀ (S : Finset (Fin n)),
          (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det ≤
          (frameMat c u (fun i => if i ∈ S then (2 : ℝ) else Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          refine ih.trans ?_
          let fS : Fin n → ℝ := fun i => if i ∈ S then (2 : ℝ) else Real.exp (b4Clamped (c i) (z ⬝ᵥ u i))
          have hfS_pos : ∀ i, 0 < fS i := fun i => by
            dsimp only [fS]; split_ifs
            · norm_num
            · exact Real.exp_pos _
          have hstep_eq : frameMat c u (fun i => if i ∈ insert a S then (2 : ℝ) else Real.exp (b4Clamped (c i) (z ⬝ᵥ u i))) =
              frameMat c u fS + (c a * (2 - Real.exp (b4Clamped (c a) (z ⬝ᵥ u a)))) • vecMulVec (u a) (u a) := by
            unfold frameMat
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            have hrest : ∑ i ∈ Finset.univ.erase a,
                (c i * (if i ∈ insert a S then (2 : ℝ) else Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))) • vecMulVec (u i) (u i) =
                ∑ i ∈ Finset.univ.erase a, (c i * fS i) • vecMulVec (u i) (u i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i ≠ a := (Finset.mem_erase.mp hi).1
              simp [fS, hne]
            rw [hrest]; simp only [Finset.mem_insert_self, ↓reduceIte, fS, ha]
            ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [hstep_eq]
          have h2ge : Real.exp (b4Clamped (c a) (z ⬝ᵥ u a)) ≤ 2 := by
            rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.mpr (hb4_hi a _)
          exact det_le_det_add_smul_vecMulVec (frameMat_posDef hP hfS_pos) (u a)
            (mul_nonneg (hc a).le (sub_nonneg.mpr h2ge))
      have h2mat : frameMat c u (fun _ => (2 : ℝ)) = (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
        unfold frameMat; rw [← hP.resolution, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_smul]; congr 1; ring
      have hfin := hraise Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte] at hfin
      rw [h2mat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hfin
      exact hfin
    have hlogM : Real.log (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det ≤ (k : ℝ) * Real.log 2 := by
      have hdet_pos : 0 < (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det :=
        (frameMat_posDef hP fun i => Real.exp_pos _).det_pos
      calc Real.log (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det
          ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log hdet_pos hM_le
        _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
    have hlogS : (k : ℝ) * Real.log (3 / 5) ≤ ∑ i : Fin n, c i * Real.log (Real.exp (b4Clamped (c i) (z ⬝ᵥ u i))) := by
      simp_rw [Real.log_exp]
      rw [← parseval_frame_weight_sum hP, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb4_lo i _) (hc i).le
    have hdiff : (k : ℝ) * Real.log 2 - (k : ℝ) * Real.log (3 / 5) = (k : ℝ) * Real.log (10 / 3) := by
      rw [← hlog_add]; ring
    linarith only [hlogM, hlogS, hdiff]
  have hψ_cont : Continuous ψ := by
    have hM_cont : Continuous (fun z : Fin k → ℝ => frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      have heq : (fun z : Fin k → ℝ => frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i))) a b) =
          fun z => ∑ i : Fin n, c i * Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)) * (u i a * u i b) := by
        ext z; unfold frameMat; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]
      rw [heq]
      refine cont_finset_sum Finset.univ fun i _ => ?_
      have hdot_c : Continuous (fun z : Fin k → ℝ => z ⬝ᵥ u i) :=
        cont_finset_sum Finset.univ fun a _ => (continuous_apply a).mul continuous_const
      exact (continuous_const.mul (Real.continuous_exp.comp ((b4Clamped_continuous (c i)).comp hdot_c))).mul continuous_const
    have hdet_c : Continuous (fun z : Fin k → ℝ => (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det) :=
      hM_cont.matrix_det
    have hlogdet_c : Continuous (fun z : Fin k → ℝ => Real.log (frameMat c u (fun i => Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))).det) :=
      Continuous.log hdet_c fun z => (frameMat_posDef hP fun i => Real.exp_pos _).det_pos.ne'
    have hsum_c : Continuous (fun z : Fin k → ℝ => ∑ i : Fin n, c i * Real.log (Real.exp (b4Clamped (c i) (z ⬝ᵥ u i)))) := by
      simp_rw [Real.log_exp]
      refine cont_finset_sum Finset.univ fun i _ => ?_
      have hdot_c : Continuous (fun z : Fin k → ℝ => z ⬝ᵥ u i) :=
        cont_finset_sum Finset.univ fun a _ => (continuous_apply a).mul continuous_const
      exact continuous_const.mul ((b4Clamped_continuous (c i)).comp hdot_c)
    exact hlogdet_c.sub hsum_c
  set C0 : ℝ := (2 : ℝ) ^ k * (∏ i : Fin n, (c i) ^ (c i / 2))
  have hC0_pos : 0 < C0 := mul_pos (pow_pos (by norm_num) k)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hc i) _)
  have hψ_int : Integrable (fun z : Fin k → ℝ => gaussPdfK k z * ψ z) := by
    refine ((integrable_gaussPdfK k).const_mul ((k : ℝ) * Real.log (10 / 3))).mono'
      ((gaussPdfK_continuous k).mul hψ_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdfK_pos k z), abs_of_nonneg (hψ_nn z)]
    have h1 := mul_le_mul_of_nonneg_left (hψ_ub z) (gaussPdfK_pos k z).le
    linarith only [h1, show ((k : ℝ) * Real.log (10 / 3)) * gaussPdfK k z = gaussPdfK k z * ((k : ℝ) * Real.log (10 / 3)) by ring]
  have hexp_int : Integrable (fun z : Fin k → ℝ => gaussPdfK k z * Real.exp (ψ z)) := by
    refine ((integrable_gaussPdfK k).const_mul (Real.exp ((k : ℝ) * Real.log (10 / 3)))).mono'
      ((gaussPdfK_continuous k).mul (Real.continuous_exp.comp hψ_cont)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdfK_pos k z), abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hψ_ub z)) (gaussPdfK_pos k z).le
    linarith only [h1, show Real.exp ((k : ℝ) * Real.log (10 / 3)) * gaussPdfK k z =
      gaussPdfK k z * Real.exp ((k : ℝ) * Real.log (10 / 3)) by ring]
  have hvol_exp_le : C0 * Real.exp (∫ z : Fin k → ℝ, gaussPdfK k z * ψ z) ≤
      (k.factorial : ℝ) * (volume K).toReal := by
    set M := ∫ z : Fin k → ℝ, gaussPdfK k z * ψ z
    have hjensen : Real.exp M ≤ ∫ z : Fin k → ℝ, gaussPdfK k z * Real.exp (ψ z) := by
      have hlin_int : Integrable (fun z : Fin k → ℝ => Real.exp M * (gaussPdfK k z + gaussPdfK k z * ψ z - M * gaussPdfK k z)) :=
        (((integrable_gaussPdfK k).add hψ_int).sub ((integrable_gaussPdfK k).const_mul M)).const_mul _
      have hpt : ∀ z : Fin k → ℝ,
          Real.exp M * (gaussPdfK k z + gaussPdfK k z * ψ z - M * gaussPdfK k z) ≤
            gaussPdfK k z * Real.exp (ψ z) := fun z => by
        have he := Real.add_one_le_exp (ψ z - M)
        have hmul := mul_le_mul_of_nonneg_left he (mul_nonneg (gaussPdfK_pos k z).le (Real.exp_pos M).le)
        have hrhs : gaussPdfK k z * Real.exp M * Real.exp (ψ z - M) = gaussPdfK k z * Real.exp (ψ z) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hlhs : gaussPdfK k z * Real.exp M * (ψ z - M + 1) =
            Real.exp M * (gaussPdfK k z + gaussPdfK k z * ψ z - M * gaussPdfK k z) := by ring
        linarith only [hmul, hrhs, hlhs]
      have hint_le := MeasureTheory.integral_mono hlin_int hexp_int hpt
      rw [integral_const_mul,
          integral_sub (f := fun z => gaussPdfK k z + gaussPdfK k z * ψ z) (g := fun z => M * gaussPdfK k z)
            ((integrable_gaussPdfK k).add hψ_int) ((integrable_gaussPdfK k).const_mul M),
          integral_add (integrable_gaussPdfK k) hψ_int, integral_const_mul, integral_gaussPdfK k] at hint_le
      have hsimp : Real.exp M * (1 + M - M * 1) = Real.exp M := by ring
      rwa [hsimp] at hint_le
    have hcl_enn : ENNReal.ofReal (C0 * ∫ z : Fin k → ℝ, gaussPdfK k z * Real.exp (ψ z)) ≤
        ENNReal.ofReal (k.factorial : ℝ) * volume K := by
      have h1 : ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (C0 * (gaussPdfK k z * Real.exp (ψ z))) ≤
          ENNReal.ofReal (k.factorial : ℝ) * volume K := by
        refine (lintegral_mono fun z => ?_).trans hcov
        refine ENNReal.ofReal_le_ofReal ?_
        have he := Real.exp_le_exp.mpr (hclamp_pt z)
        have hmul := mul_le_mul_of_nonneg_left he (mul_nonneg hC0_pos.le (gaussPdfK_pos k z).le)
        dsimp only [C0] at hmul ⊢
        linarith only [hmul, show (2 : ℝ) ^ k * (∏ i : Fin n, c i ^ (c i / 2)) * (gaussPdfK k z * Real.exp (ψ z)) =
          (2 : ℝ) ^ k * (∏ i : Fin n, c i ^ (c i / 2)) * gaussPdfK k z * Real.exp (ψ z) by ring]
      rw [← ofReal_integral_eq_lintegral_ofReal (hexp_int.const_mul C0)
          (Filter.Eventually.of_forall fun z => mul_nonneg hC0_pos.le (mul_nonneg (gaussPdfK_pos k z).le (Real.exp_pos _).le)),
          integral_const_mul] at h1
      exact h1
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin) hcl_enn
    rw [ENNReal.toReal_ofReal (mul_nonneg hC0_pos.le (integral_nonneg fun z => mul_nonneg (gaussPdfK_pos k z).le (Real.exp_pos _).le)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hreal
    exact (mul_le_mul_of_nonneg_left hjensen hC0_pos.le).trans hreal
  have hM_ge_D : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i * c j * b4PairV (c i) (c j) (u i ⬝ᵥ u j) ≤
      ∫ z : Fin k → ℝ, gaussPdfK k z * ψ z := by
    have hterm_int : ∀ i j : Fin n,
        Integrable (fun z : Fin k → ℝ =>
          gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
            (c i * c j * (u i ⬝ᵥ u j) ^ 2 * (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2))) := fun i j => by
      have hdot_c : ∀ l : Fin n, Continuous (fun z : Fin k → ℝ => z ⬝ᵥ u l) := fun l =>
        cont_finset_sum Finset.univ fun a _ => (continuous_apply a).mul continuous_const
      set K_ij := c2pt (Real.log (10 / 3)) * (1 / 2) * (c i * c j * (u i ⬝ᵥ u j) ^ 2) * 4
      refine ((integrable_gaussPdfK k).const_mul K_ij).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact ((gaussPdfK_continuous k).mul (continuous_const.mul (continuous_const.mul
          (((b4Clamped_continuous (c i)).comp (hdot_c i) |>.sub
            ((b4Clamped_continuous (c j)).comp (hdot_c j))).pow 2)))).aestronglyMeasurable
      · have hdiff : |b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)| ≤ 2 := by
          have h1 := b4Clamped_abs_le_one (c i) (z ⬝ᵥ u i)
          have h2 := b4Clamped_abs_le_one (c j) (z ⬝ᵥ u j)
          exact (abs_sub _ _).trans (by linarith only [h1, h2])
        have hsq : (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2 ≤ 4 := by
          rw [← sq_abs]; nlinarith only [hdiff, abs_nonneg (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j))]
        have hc_nn : 0 ≤ c2pt (Real.log (10 / 3)) * (1 / 2) * (c i * c j * (u i ⬝ᵥ u j) ^ 2) :=
          mul_nonneg (mul_nonneg hc2_nn (by norm_num)) (mul_nonneg (mul_nonneg (hc i).le (hc j).le) (sq_nonneg _))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdfK_pos k z),
            abs_of_nonneg (mul_nonneg (mul_nonneg hc2_nn (by norm_num))
              (mul_nonneg (mul_nonneg (mul_nonneg (hc i).le (hc j).le) (sq_nonneg _)) (sq_nonneg _)))]
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hc_nn) (gaussPdfK_pos k z).le
        dsimp only [K_ij]; linarith only [hmul,
          show gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) * (c i * c j * (u i ⬝ᵥ u j) ^ 2 *
            (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) =
            gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) * (c i * c j * (u i ⬝ᵥ u j) ^ 2) *
            (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2) by ring,
          show c2pt (Real.log (10 / 3)) * (1 / 2) * (c i * c j * (u i ⬝ᵥ u j) ^ 2) * 4 * gaussPdfK k z =
            gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) * (c i * c j * (u i ⬝ᵥ u j) ^ 2) * 4) by ring]
    have hsum_int : Integrable (fun z : Fin k → ℝ =>
        gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 *
            (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) := by
      have heq : (fun z : Fin k → ℝ =>
          gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
            ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 *
              (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) =
          fun z => ∑ i : Fin n, ∑ j : Fin n,
            gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
              (c i * c j * (u i ⬝ᵥ u j) ^ 2 *
                (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) := by
        ext z; simp only [Finset.mul_sum]
      rw [heq]
      exact int_finset_sum Finset.univ fun i _ => int_finset_sum Finset.univ fun j _ => hterm_int i j
    have hint_mono := MeasureTheory.integral_mono hsum_int hψ_int fun z =>
      mul_le_mul_of_nonneg_left (hψ_ge_pair z) (gaussPdfK_pos k z).le
    refine le_trans ?_ hint_mono
    have heq_lhs : (∫ z : Fin k → ℝ,
        gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 *
            (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i * c j * b4PairV (c i) (c j) (u i ⬝ᵥ u j) := by
      have hdist : (fun z : Fin k → ℝ =>
          gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
            ∑ i : Fin n, ∑ j : Fin n, c i * c j * (u i ⬝ᵥ u j) ^ 2 *
              (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) =
          fun z => ∑ i : Fin n, ∑ j : Fin n,
            gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
              (c i * c j * (u i ⬝ᵥ u j) ^ 2 *
                (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2)) := by
        ext z; simp only [Finset.mul_sum]
      rw [hdist, integral_finset_sum_eq Finset.univ fun i _ =>
        int_finset_sum Finset.univ fun j _ => hterm_int i j]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum_eq Finset.univ fun j _ => hterm_int i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpull : (fun z : Fin k → ℝ =>
          gaussPdfK k z * (c2pt (Real.log (10 / 3)) * (1 / 2) *
            (c i * c j * (u i ⬝ᵥ u j) ^ 2 *
              (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2))) =
          fun z => (1 / 2 * (c i * c j) * (c2pt (Real.log (10 / 3)) * (u i ⬝ᵥ u j) ^ 2)) *
            (gaussPdfK k z * (b4Clamped (c i) (z ⬝ᵥ u i) - b4Clamped (c j) (z ⬝ᵥ u j)) ^ 2) := by
        ext z; ring
      rw [hpull, integral_const_mul]
      have h2d := integral_gaussPdfK_pair hk (hP.u_norm_sq i) (hP.u_norm_sq j)
        (F := fun x y => (b4Clamped (c i) x - b4Clamped (c j) y) ^ 2)
        (by
          have hsub : Continuous (fun p : ℝ × ℝ => b4Clamped (c i) p.1 - b4Clamped (c j) p.2) :=
            ((b4Clamped_continuous (c i)).comp continuous_fst).sub ((b4Clamped_continuous (c j)).comp continuous_snd)
          change Continuous (fun p : ℝ × ℝ => (b4Clamped (c i) p.1 - b4Clamped (c j) p.2) ^ 2)
          exact hsub.pow 2)
        (M := 4) (fun x y => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 := b4Clamped_abs_le_one (c i) x
          have h2 := b4Clamped_abs_le_one (c j) y
          have h3 : |b4Clamped (c i) x - b4Clamped (c j) y| ≤ 2 := (abs_sub _ _).trans (by linarith only [h1, h2])
          nlinarith only [h3, abs_nonneg (b4Clamped (c i) x - b4Clamped (c j) y)])
      dsimp only at h2d
      rw [h2d]; unfold b4PairV; ring
    exact le_of_eq heq_lhs.symm
  have hent := parseval_frame_b4_entropy_bound hn hP hc
  dsimp only at hent
  have hprod_exp : (∏ i : Fin n, (c i) ^ (c i / 2)) = Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n, c i * Real.log (c i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hc i)]; congr 1; ring
  have hC0_exp : C0 * Real.exp (∫ z : Fin k → ℝ, gaussPdfK k z * ψ z) =
      (2 : ℝ) ^ k * Real.exp ((1 / 2 : ℝ) * (∑ i : Fin n, c i * Real.log (c i)) +
        ∫ z : Fin k → ℝ, gaussPdfK k z * ψ z) := by
    dsimp only [C0]; rw [hprod_exp, Real.exp_add]; ring
  have hstep : (2 : ℝ) ^ k *
      Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000 : ℝ) / 2 * ((k : ℝ) / (n : ℝ)))) ≤
      (k.factorial : ℝ) * (volume K).toReal := by
    refine le_trans ?_ hvol_exp_le
    rw [hC0_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith only [hent, hM_ge_D]
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_mul_eq_mul_div, div_le_iff₀ hkf_pos]
  linarith only [hstep]

end ReverseBrunnMinkowskiLB
