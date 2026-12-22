module

public import ReverseBrunnMinkowskiLB.Truncation
public import ReverseBrunnMinkowskiLB.ScalarC2pt
public import ReverseBrunnMinkowskiLB.GaussianMehler
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ReverseBrunnMinkowskiLB.SzaszFull


open scoped BigOperators
open MeasureTheory Real Set Finset

public section

namespace ReverseBrunnMinkowskiLB

@[expose] noncomputable def stdNormTail (s : ℝ) : ℝ :=
  ∫ x in Ioi s, stdGaussPdf x

@[expose] noncomputable def invMills (s : ℝ) : ℝ :=
  stdGaussPdf s / stdNormTail |s|

@[expose] noncomputable def invMillsNorm (s : ℝ) : ℝ :=
  invMills s / Real.sqrt (2 / Real.pi)

@[expose] noncomputable def tMap (s : ℝ) : ℝ :=
  if 0 ≤ s then -Real.log (2 * stdNormTail s) else Real.log (2 * stdNormTail (-s))

lemma stdNormTail_pos (s : ℝ) : 0 < stdNormTail s := by
  unfold stdNormTail
  have hint : IntegrableOn stdGaussPdf (Ioi s) volume := integrable_stdGaussPdf.integrableOn
  refine MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (stdGaussPdf_pos x).le) hint |>.mpr ?_
  have hsup : Function.support stdGaussPdf = univ :=
    Set.eq_univ_of_forall (fun x => (stdGaussPdf_pos x).ne')
  rw [hsup, univ_inter, Real.volume_Ioi]
  simp

lemma stdNormTail_zero : stdNormTail 0 = 1 / 2 := by
  unfold stdNormTail
  have h := integral_comp_abs (f := stdGaussPdf)
  have heq : (fun x : ℝ => stdGaussPdf |x|) = stdGaussPdf := by
    ext x; rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, stdGaussPdf_neg]
  rw [heq, integral_stdGaussPdf] at h
  linarith

lemma stdNormTail_le_half {s : ℝ} (hs : 0 ≤ s) : stdNormTail s ≤ 1 / 2 := by
  rw [← stdNormTail_zero]
  unfold stdNormTail
  exact setIntegral_mono_set integrable_stdGaussPdf.integrableOn
    (Filter.Eventually.of_forall fun x => (stdGaussPdf_pos x).le)
    (Filter.Eventually.of_forall fun x hx => lt_of_le_of_lt hs hx)

lemma stdNormTail_strictAnti : StrictAnti stdNormTail := by
  intro a b hab
  unfold stdNormTail
  have hsplit : ∫ x in Ioi a, stdGaussPdf x =
      (∫ x in Ioc a b, stdGaussPdf x) + ∫ x in Ioi b, stdGaussPdf x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
        Ioc_union_Ioi_eq_Ioi hab.le]
  have hpos : 0 < ∫ x in Ioc a b, stdGaussPdf x := by
    refine setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (stdGaussPdf_pos x).le)
      integrable_stdGaussPdf.integrableOn |>.mpr ?_
    have hsup : Function.support stdGaussPdf = univ :=
      Set.eq_univ_of_forall (fun x => (stdGaussPdf_pos x).ne')
    rw [hsup, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  linarith

lemma tMap_neg (s : ℝ) : tMap (-s) = -tMap s := by
  unfold tMap
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : ¬ 0 ≤ s := not_le.mpr hs
    have h2 : 0 ≤ -s := by linarith
    simp [h1, h2]
  · simp [stdNormTail_zero]
  · have h1 : 0 ≤ s := hs.le
    have h2 : ¬ 0 ≤ -s := by linarith
    simp [h1, h2]

theorem tMap_strictMono : StrictMono tMap := by
  have hpos_mono : ∀ {a b : ℝ}, 0 ≤ a → a < b → tMap a < tMap b := by
    intro a b ha hab
    unfold tMap
    simp only [ha, (le_trans ha hab.le), ↓reduceIte]
    have hta : 0 < 2 * stdNormTail a := mul_pos (by norm_num) (stdNormTail_pos a)
    have htb : 0 < 2 * stdNormTail b := mul_pos (by norm_num) (stdNormTail_pos b)
    have hlt : 2 * stdNormTail b < 2 * stdNormTail a := by
      linarith [stdNormTail_strictAnti hab]
    linarith [Real.log_lt_log htb hlt]
  have h0 : tMap 0 = 0 := by simp [tMap, stdNormTail_zero]
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hpos_mono ha hab
  · rcases le_or_gt 0 b with hb | hb
    · have h1 : tMap a < 0 := by
        have := hpos_mono le_rfl (neg_pos.mpr ha)
        rw [h0, tMap_neg] at this; linarith
      have h2 : 0 ≤ tMap b := by
        rcases eq_or_lt_of_le hb with rfl | hbp
        · simp [h0]
        · exact (h0 ▸ hpos_mono le_rfl hbp).le
      linarith
    · have := hpos_mono (neg_pos.mpr hb).le (neg_lt_neg hab)
      rw [tMap_neg, tMap_neg] at this; linarith

theorem tMap_pushforward_density (s : ℝ) :
    (1 / 2 : ℝ) * Real.exp (-|tMap s|) * invMills s = stdGaussPdf s := by
  have habs : |tMap s| = -Real.log (2 * stdNormTail |s|) := by
    rcases le_or_gt 0 s with hs | hs
    · have hnn : 0 ≤ tMap s := by
        rw [← show tMap 0 = 0 by simp [tMap, stdNormTail_zero]]
        exact tMap_strictMono.monotone hs
      rw [abs_of_nonneg hnn, abs_of_nonneg hs]
      simp [tMap, hs]
    · have hnp : tMap s ≤ 0 := by
        rw [← show tMap 0 = 0 by simp [tMap, stdNormTail_zero]]
        exact tMap_strictMono.monotone hs.le
      rw [abs_of_nonpos hnp, abs_of_neg hs]
      simp [tMap, not_le.mpr hs]
  rw [habs, neg_neg, Real.exp_log (mul_pos (by norm_num) (stdNormTail_pos |s|))]
  unfold invMills
  field_simp [(stdNormTail_pos |s|).ne']

theorem hasDerivAt_stdNormTail (s : ℝ) :
    HasDerivAt stdNormTail (-stdGaussPdf s) s := by
  have hrel : ∀ t : ℝ, stdNormTail t = 1 / 2 - ∫ x in (0 : ℝ)..t, stdGaussPdf x := by
    intro t
    have hsplit : ∫ x in Ioi (0 : ℝ), stdGaussPdf x =
        (∫ x in (0 : ℝ)..t, stdGaussPdf x) + ∫ x in Ioi t, stdGaussPdf x := by
      rcases le_or_gt 0 t with ht | ht
      · rw [intervalIntegral.integral_of_le ht,
            ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
            Ioc_union_Ioi_eq_Ioi ht]
      · rw [intervalIntegral.integral_of_ge ht.le]
        have hu : ∫ x in Ioi t, stdGaussPdf x =
            (∫ x in Ioc t 0, stdGaussPdf x) + ∫ x in Ioi (0 : ℝ), stdGaussPdf x := by
          rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
                integrable_stdGaussPdf.integrableOn integrable_stdGaussPdf.integrableOn,
              Ioc_union_Ioi_eq_Ioi ht.le]
        linarith
    have h0 : ∫ x in Ioi (0 : ℝ), stdGaussPdf x = 1 / 2 := stdNormTail_zero
    unfold stdNormTail; linarith
  have hftc : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, stdGaussPdf x) (stdGaussPdf s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (stdGaussPdf_continuous.intervalIntegrable 0 s)
      (stdGaussPdf_continuous.stronglyMeasurableAtFilter _ _)
      stdGaussPdf_continuous.continuousAt
  have heq : stdNormTail = (fun t : ℝ => 1 / 2 - ∫ x in (0 : ℝ)..t, stdGaussPdf x) :=
    funext hrel
  rw [heq]
  exact ((hasDerivAt_const s (1 / 2 : ℝ)).sub hftc).congr_deriv (by ring)

theorem hasDerivAt_tMap (s : ℝ) : HasDerivAt tMap (invMills s) s := by
  have hd_pos : ∀ {x : ℝ}, 0 ≤ x →
      HasDerivAt (fun t => -Real.log (2 * stdNormTail t)) (invMills x) x := by
    intro x hx
    have htail := (hasDerivAt_stdNormTail x).const_mul 2
    have hlog := htail.log (mul_pos (by norm_num) (stdNormTail_pos x)).ne'
    refine hlog.neg.congr_deriv ?_
    unfold invMills; rw [abs_of_nonneg hx]
    field_simp [(stdNormTail_pos x).ne']
  have hd_neg : ∀ {x : ℝ}, x ≤ 0 →
      HasDerivAt (fun t => Real.log (2 * stdNormTail (-t))) (invMills x) x := by
    intro x hx
    have htail : HasDerivAt (fun t => 2 * stdNormTail (-t)) (2 * stdGaussPdf x) x := by
      have hc := (hasDerivAt_stdNormTail (-x)).comp x (hasDerivAt_neg x)
      refine (hc.const_mul 2).congr_deriv ?_
      rw [stdGaussPdf_neg x]; ring
    have hlog := htail.log (mul_pos (by norm_num) (stdNormTail_pos (-x))).ne'
    refine hlog.congr_deriv ?_
    unfold invMills; rw [abs_of_nonpos hx]
    field_simp [(stdNormTail_pos (-x)).ne']
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine (hd_neg hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    simp [tMap, not_le.mpr ht]
  ·
    rw [hasDerivAt_iff_tendsto_slope]
    have hleft : Filter.Tendsto (slope tMap 0) (nhdsWithin 0 (Set.Iio 0)) (nhds (invMills 0)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hd_neg le_rfl)).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) (t := ({0}ᶜ : Set ℝ)) (fun t ht => ne_of_lt ht))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h0' : Real.log (2 * stdNormTail 0) = 0 := by simp [stdNormTail_zero]
      simp [slope_def_field, tMap, not_le.mpr ht, h0']
    have hright : Filter.Tendsto (slope tMap 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (invMills 0)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hd_pos le_rfl)).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := ({0}ᶜ : Set ℝ)) (fun t ht => ne_of_gt ht))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h0' : Real.log (2 * stdNormTail 0) = 0 := by simp [stdNormTail_zero]
      simp [slope_def_field, tMap, ht.le, h0']
    have hne : (({0}ᶜ : Set ℝ)) = Set.Iio 0 ∪ Set.Ioi 0 := by
      ext t; constructor
      · intro ht; exact lt_or_gt_of_ne ht
      · intro ht; rcases ht with h | h
        · exact ne_of_lt h
        · exact ne_of_gt h
    rw [hne, nhdsWithin_union]
    exact hleft.sup hright
  · refine (hd_pos hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp [tMap, ht.le]

lemma invMills_pos (s : ℝ) : 0 < invMills s :=
  div_pos (stdGaussPdf_pos s) (stdNormTail_pos |s|)

theorem bartheMap_injective {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (hc : ∀ i, 0 < c i) :
    Function.Injective (fun (z : Fin k → ℝ) (a : Fin k) =>
      ∑ i : Fin n, c i * Real.sqrt (c i) * tMap (z ⬝ᵥ u i) * u i a) := by
  intro z₁ z₂ heq
  by_contra hne
  have hdiff : ∑ i : Fin n, c i * Real.sqrt (c i) *
      (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * ((z₁ - z₂) ⬝ᵥ u i) = 0 := by
    have h0 : ∑ a : Fin k, (z₁ a - z₂ a) *
        ((∑ i : Fin n, c i * Real.sqrt (c i) * tMap (z₁ ⬝ᵥ u i) * u i a) -
         (∑ i : Fin n, c i * Real.sqrt (c i) * tMap (z₂ ⬝ᵥ u i) * u i a)) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => ?_)
      have h := congr_fun heq a
      dsimp only at h
      rw [h, sub_self, mul_zero]
    calc ∑ i : Fin n, c i * Real.sqrt (c i) *
            (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * ((z₁ - z₂) ⬝ᵥ u i)
        = ∑ i : Fin n, ∑ a : Fin k, (z₁ a - z₂ a) *
            (c i * Real.sqrt (c i) * (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * u i a) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = ∑ a : Fin k, (z₁ a - z₂ a) *
            ∑ i : Fin n, c i * Real.sqrt (c i) * (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * u i a := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
      _ = 0 := by
              convert h0 using 1
              refine Finset.sum_congr rfl (fun a _ => ?_)
              congr 1; rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun i _ => by ring)
  have hterm_nn : ∀ i : Fin n, 0 ≤ c i * Real.sqrt (c i) *
      (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * ((z₁ - z₂) ⬝ᵥ u i) := by
    intro i
    have hsub : (z₁ - z₂) ⬝ᵥ u i = z₁ ⬝ᵥ u i - z₂ ⬝ᵥ u i := sub_dotProduct _ _ _
    rw [hsub]
    have hcs : 0 ≤ c i * Real.sqrt (c i) := mul_nonneg (hc i).le (Real.sqrt_nonneg _)
    rcases le_or_gt (z₂ ⬝ᵥ u i) (z₁ ⬝ᵥ u i) with h | h
    · exact mul_nonneg (mul_nonneg hcs (sub_nonneg.mpr (tMap_strictMono.monotone h))) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hcs (sub_nonpos.mpr (tMap_strictMono.monotone h.le)))
        (sub_nonpos.mpr h.le)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hdiff
  have hdot_zero : ∀ i : Fin n, (z₁ - z₂) ⬝ᵥ u i = 0 := by
    intro i
    have hi := hall_zero i (Finset.mem_univ i)
    have hsub : (z₁ - z₂) ⬝ᵥ u i = z₁ ⬝ᵥ u i - z₂ ⬝ᵥ u i := sub_dotProduct _ _ _
    rw [hsub] at hi ⊢
    by_contra hnz
    have hcs : 0 < c i * Real.sqrt (c i) := mul_pos (hc i) (Real.sqrt_pos.mpr (hc i))
    rcases lt_or_gt_of_ne hnz with h | h
    · have h1 : z₁ ⬝ᵥ u i < z₂ ⬝ᵥ u i := by linarith
      have h2 : tMap (z₁ ⬝ᵥ u i) < tMap (z₂ ⬝ᵥ u i) := tMap_strictMono h1
      have : 0 < c i * Real.sqrt (c i) *
          (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * (z₁ ⬝ᵥ u i - z₂ ⬝ᵥ u i) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcs (sub_neg.mpr h2)) h
      linarith
    · have h1 : z₂ ⬝ᵥ u i < z₁ ⬝ᵥ u i := by linarith
      have h2 : tMap (z₂ ⬝ᵥ u i) < tMap (z₁ ⬝ᵥ u i) := tMap_strictMono h1
      have : 0 < c i * Real.sqrt (c i) *
          (tMap (z₁ ⬝ᵥ u i) - tMap (z₂ ⬝ᵥ u i)) * (z₁ ⬝ᵥ u i - z₂ ⬝ᵥ u i) :=
        mul_pos (mul_pos hcs (sub_pos.mpr h2)) h
      linarith
  have hnorm_zero : ∑ a : Fin k, (z₁ a - z₂ a) ^ 2 = 0 := by
    have h1 : star (z₁ - z₂) ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (z₁ - z₂) =
        ∑ a : Fin k, (z₁ a - z₂ a) ^ 2 := by simp [dotProduct, sq]
    rw [← h1, ← hP.resolution]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have : u i ⬝ᵥ (z₁ - z₂) = 0 := by rw [dotProduct_comm]; exact hdot_zero i
    simp [this]
  have hall_eq := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (z₁ a - z₂ a))).mp hnorm_zero
  apply hne; ext a
  have := sq_eq_zero_iff.mp (hall_eq a (Finset.mem_univ a))
  linarith

end ReverseBrunnMinkowskiLB
