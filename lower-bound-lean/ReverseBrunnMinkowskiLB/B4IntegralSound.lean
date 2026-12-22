module

public import ReverseBrunnMinkowskiLB.B4ExpQuadSound
public import ReverseBrunnMinkowskiLB.B4GridCert
public import ReverseBrunnMinkowskiLB.GaussMehlerJoint
public import ReverseBrunnMinkowskiLB.MehlerEvenBound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


open scoped BigOperators
open Real MeasureTheory Set Finset

public section

namespace ReverseBrunnMinkowskiLB


@[expose] noncomputable def b4Clamped (c x : ℝ) : ℝ :=
  min (Real.log 2) (max (Real.log (3 / 5)) (Real.log (invMillsNorm x) + Real.log c / 2))

lemma invMills_even (x : ℝ) : invMills (-x) = invMills x := by
  unfold invMills; rw [stdGaussPdf_neg, abs_neg]

lemma invMillsNorm_even (x : ℝ) : invMillsNorm (-x) = invMillsNorm x := by
  unfold invMillsNorm; rw [invMills_even]

lemma b4Clamped_even (c x : ℝ) : b4Clamped c (-x) = b4Clamped c x := by
  unfold b4Clamped; rw [invMillsNorm_even]

lemma b4Clamped_ge_logA (c x : ℝ) : Real.log (3 / 5) ≤ b4Clamped c x := by
  unfold b4Clamped
  refine le_min ?_ (le_max_left _ _)
  exact Real.log_le_log (by norm_num) (by norm_num)

lemma b4Clamped_le_logB (c x : ℝ) : b4Clamped c x ≤ Real.log 2 :=
  min_le_left _ _

lemma b4Clamped_abs_le_one (c x : ℝ) : |b4Clamped c x| ≤ 1 := by
  have hA := b4LogA_sound
  have hB := b4LogB_sound
  unfold b4LogALo b4LogAHi b4GSc at hA
  unfold b4LogBLo b4LogBHi b4GSc at hB
  rw [abs_le]
  constructor
  · linarith [b4Clamped_ge_logA c x, hA.1]
  · linarith [b4Clamped_le_logB c x, hB.2]

lemma invMills_continuous : Continuous invMills := by
  unfold invMills
  have hT_cont : Continuous stdNormTail :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_stdNormTail s).continuousAt
  exact stdGaussPdf_continuous.div (hT_cont.comp continuous_abs) (fun s => (stdNormTail_pos |s|).ne')

lemma invMillsNorm_continuous : Continuous invMillsNorm := by
  unfold invMillsNorm; exact invMills_continuous.div_const _

lemma b4Clamped_continuous (c : ℝ) : Continuous (b4Clamped c) := by
  unfold b4Clamped
  exact continuous_const.min (continuous_const.max
    ((invMillsNorm_continuous.log fun x => (invMillsNorm_pos x).ne').add continuous_const))

lemma invMills_monotoneOn_Ici : MonotoneOn invMills (Ici (0 : ℝ)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => invMills t * (invMills t - t))
    (convex_Ici 0) ?_ ?_ ?_
  · exact invMills_continuous.continuousOn
  · intro t ht
    exact (hasDerivWithinAt_invMills_Ici (le_of_lt (by simpa [interior_Ici] using ht))).mono interior_subset
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact mul_nonneg (invMills_pos t).le (sub_nonneg.mpr (self_lt_invMills ht0).le)

lemma log_invMillsNorm_monotoneOn_Ici : MonotoneOn (fun t => Real.log (invMillsNorm t)) (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have hm := invMills_monotoneOn_Ici ha hb hab
  refine Real.log_le_log (invMillsNorm_pos a) ?_
  unfold invMillsNorm
  exact div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)

lemma b4Clamped_monotoneOn_Ici (c : ℝ) : MonotoneOn (b4Clamped c) (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  unfold b4Clamped
  have h := log_invMillsNorm_monotoneOn_Ici ha hb hab
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

lemma b4Clamped_f2_nonneg (c : ℝ) :
    0 ≤ ∫ x : ℝ, b4Clamped c x * hermite2 x * stdGaussPdf x := by
  set z := b4Clamped c
  have hcz : Continuous z := b4Clamped_continuous c
  have hbz : ∀ x, |z x| ≤ 1 := b4Clamped_abs_le_one c
  have h1 : ∀ x : ℝ, 0 ≤ (z x - z 1) * hermite2 x * stdGaussPdf x := by
    intro x
    have hzx : z x = z |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]; dsimp only [z]; rw [b4Clamped_even]
    rw [hzx]
    have hpdf := (stdGaussPdf_pos x).le
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have hz_le : z |x| ≤ z 1 := b4Clamped_monotoneOn_Ici c (abs_nonneg x) (by norm_num) hx1
      have hh2_le : hermite2 x ≤ 0 := by
        unfold hermite2
        refine div_nonpos_of_nonpos_of_nonneg ?_ hs2.le
        have : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        linarith
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz_le) hh2_le) hpdf
    · have hz_ge : z 1 ≤ z |x| := b4Clamped_monotoneOn_Ici c (by norm_num) (abs_nonneg x) hx1.le
      have hh2_ge : 0 ≤ hermite2 x := by
        unfold hermite2
        refine div_nonneg ?_ hs2.le
        have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        linarith
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hz_ge) hh2_ge) hpdf
  have hih : Integrable (fun x : ℝ => hermite2 x * stdGaussPdf x) := by
    have hrew : (fun x : ℝ => hermite2 x * stdGaussPdf x) =
        fun x => (Real.sqrt 2)⁻¹ * (x ^ 2 * stdGaussPdf x - stdGaussPdf x) := by
      ext x; unfold hermite2; ring
    rw [hrew]; exact ((integrable_pow_mul_stdGaussPdf 2).sub integrable_stdGaussPdf).const_mul _
  have hizh : Integrable (fun x : ℝ => z x * hermite2 x * stdGaussPdf x) := by
    have hdom : Integrable (fun x : ℝ => (1 + x ^ 2) * stdGaussPdf x) :=
      ((integrable_stdGaussPdf).add (integrable_pow_mul_stdGaussPdf 2)).congr
        (Filter.Eventually.of_forall fun x => by change stdGaussPdf x + x ^ 2 * stdGaussPdf x = (1 + x ^ 2) * stdGaussPdf x; ring)
    refine hdom.mono' ((hcz.mul (by unfold hermite2; fun_prop)).mul stdGaussPdf_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
    have hh2 : |hermite2 x| ≤ 1 + x ^ 2 := by
      unfold hermite2
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      have ha : |x ^ 2 - 1| ≤ x ^ 2 + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x), abs_one])
      have hs : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_self (abs_nonneg _) hs).trans (by linarith)
    have hm := mul_le_mul (hbz x) hh2 (abs_nonneg _) zero_le_one
    rw [one_mul] at hm
    exact mul_le_mul_of_nonneg_right hm (stdGaussPdf_pos x).le
  have hnonneg : 0 ≤ ∫ x : ℝ, (z x - z 1) * hermite2 x * stdGaussPdf x := integral_nonneg h1
  have hsub : (fun x : ℝ => (z x - z 1) * hermite2 x * stdGaussPdf x) =
      fun x => z x * hermite2 x * stdGaussPdf x - z 1 * (hermite2 x * stdGaussPdf x) := by
    ext x; ring
  rw [hsub, integral_sub hizh (hih.const_mul (z 1)), integral_const_mul, gauss_expect_hermite2,
      mul_zero, sub_zero] at hnonneg
  exact hnonneg


@[expose] def b4SegOkForShi (s : B4Seg) (shi : Int) : Bool :=
  let b := s.2.1
  let bhR := s.2.2.2.2.2.2.2.1
  let ahB := s.2.2.2.2.2.2.2.2.1
  let y1h := s.2.2.2.2.2.2.2.2.2.2.1 + shi
  decide (0 ≤ bhR) ||
    (decide (b4LogAHi < y1h) && decide (b4LogAHi ≤ ahB + b4Fdiv (bhR * b) b4GSc + shi))

@[expose] def b4CheckSegChain (cur : Int) : List B4Seg → Bool
  | [] => decide (cur == 6 * b4GSc)
  | s :: rest =>
      decide (s.1 == cur && s.2.2.2.1 + (-10 * b4GSc) <= b4LogALo) &&
        b4CheckSegChain s.2.1 rest

@[expose] def b4CheckCGridStruct : List (Nat × Nat × Nat) → Bool
  | [] => false
  | [c] => decide (c.1 == 10000)
  | c0 :: c1 :: rest => decide (c0.1 < c1.1) && b4CheckCGridStruct (c1 :: rest)

private theorem b4SegChain_ok : b4CheckSegChain 0 b4SegsLit = true := by decide +kernel

private theorem b4Segs_ok_for_cgrid :
    b4CGridTable.all (fun c => decide (c.1 == 0) || b4SegsLit.all (fun s => b4SegOkForShi s (-(c.2.1 : Int)))) = true := by
  decide +kernel

private theorem b4CGrid_head_zero : (b4CGridTable.headD (1, 0, 0)).1 = 0 := by decide +kernel

private theorem b4CGrid_struct_ok : b4CheckCGridStruct b4CGridTable = true := by decide +kernel

private theorem b4BinTable_knots_ok :
    b4BinTable.all (fun b =>
      decide (b.1 < b.2.1 &&
        (b.1 < 2890 → b.2.1 <= 2890) &&
        (b.1 < 3300 → b.2.1 <= 3300) &&
        (b.1 < 4100 → b.2.1 <= 4100) &&
        (b.1 < 4780 → b.2.1 <= 4780))) = true := by decide +kernel

private theorem b4CheckBins_all :
    b4CheckBinSliceAux b4SegsLit b4CGridTable b4BinTable = true := by
  have hjoin : ∀ (cs1 cs2 : List (Nat × Nat × Nat)) (cM : Nat × Nat × Nat)
      (bs1 bs2 : List (Nat × Nat × Int × Int × Int × Int × Int × Int)),
      b4CheckBinSliceAux b4SegsLit (cs1 ++ [cM]) bs1 = true →
      b4CheckBinSliceAux b4SegsLit (cM :: cs2) bs2 = true →
      b4CheckBinSliceAux b4SegsLit (cs1 ++ cM :: cs2) (bs1 ++ bs2) = true := by
    intro cs1
    induction cs1 with
    | nil =>
      intro cs2 cM bs1 bs2 h1 h2
      cases bs1 with
      | nil => simpa using h2
      | cons _ _ => simp [b4CheckBinSliceAux, b4CheckBinSliceLoop] at h1
    | cons a rest ih =>
      intro cs2 cM bs1 bs2 h1 h2
      cases rest with
      | nil =>
        cases bs1 with
        | nil => simp [b4CheckBinSliceAux, b4CheckBinSliceLoop] at h1
        | cons b0 bs1' =>
          cases bs1' with
          | nil =>
            simp only [List.cons_append, List.nil_append, b4CheckBinSliceAux, b4CheckBinSliceLoop,
              Bool.and_eq_true, Bool.and_true] at h1 h2 ⊢
            exact ⟨h1, h2⟩
          | cons _ _ => simp [b4CheckBinSliceAux, b4CheckBinSliceLoop] at h1
      | cons a1 rest' =>
        cases bs1 with
        | nil => simp [b4CheckBinSliceAux, b4CheckBinSliceLoop] at h1
        | cons b0 bs1' =>
          simp only [List.cons_append, b4CheckBinSliceAux, b4CheckBinSliceLoop, Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, ih cs2 cM bs1' bs2 h1.2 h2⟩
  have hlenC : b4CGridTable.length = 237 := by decide +kernel
  have hlenB : b4BinTable.length = 236 := by decide +kernel
  have hslice : ∀ (k : Nat) (hk : k < 236),
      ∀ (n : Nat) (hkn : k + n ≤ 236),
      (b4CGridTable.drop k).take (n + 1) =
        (b4CGridTable.drop k).take n ++ [b4CGridTable[k + n]'(by rw [hlenC]; omega)] := by
    intro k hk n hkn
    have h1 : k + n < b4CGridTable.length := by rw [hlenC]; omega
    rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h1]; rfl
  have hstep : ∀ (m : Nat) (hm : m ≤ 180),
      b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop m).take 31) ((b4BinTable.drop m).take 30) = true →
      b4CheckBinSliceAux b4SegsLit (b4CGridTable.drop (m + 30)) (b4BinTable.drop (m + 30)) = true →
      b4CheckBinSliceAux b4SegsLit (b4CGridTable.drop m) (b4BinTable.drop m) = true := by
    intro m hm h1 h2
    have hm30 : m + 30 < b4CGridTable.length := by rw [hlenC]; omega
    have hC1 : (b4CGridTable.drop m).take 31 =
        (b4CGridTable.drop m).take 30 ++ [b4CGridTable[m + 30]'hm30] := hslice m (by omega) 30 (by omega)
    have hC2 : b4CGridTable.drop (m + 30) = b4CGridTable[m + 30]'hm30 :: b4CGridTable.drop (m + 31) := by
      rw [← List.cons_getElem_drop_succ (h := hm30)]
    have hCall : b4CGridTable.drop m =
        (b4CGridTable.drop m).take 30 ++ b4CGridTable[m + 30]'hm30 :: b4CGridTable.drop (m + 31) := by
      rw [← hC2, ← List.drop_drop, List.take_append_drop]
    have hBall : b4BinTable.drop m = (b4BinTable.drop m).take 30 ++ b4BinTable.drop (m + 30) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [hC1] at h1; rw [hC2] at h2; rw [hCall, hBall]
    exact hjoin _ _ _ _ _ h1 h2
  have h7 : b4CheckBinSliceAux b4SegsLit (b4CGridTable.drop 210) (b4BinTable.drop 210) = true := by
    have htC : (b4CGridTable.drop 210).take 27 = b4CGridTable.drop 210 :=
      List.take_of_length_le (by rw [List.length_drop, hlenC])
    have htB : (b4BinTable.drop 210).take 26 = b4BinTable.drop 210 :=
      List.take_of_length_le (by rw [List.length_drop, hlenB])
    simpa [htC, htB] using b4CheckBins_7
  have h6 := hstep 180 (by omega) b4CheckBins_6 h7
  have h5 := hstep 150 (by omega) b4CheckBins_5 h6
  have h4 := hstep 120 (by omega) b4CheckBins_4 h5
  have h3 := hstep 90 (by omega) b4CheckBins_3 h4
  have h2 := hstep 60 (by omega) b4CheckBins_2 h3
  have h1 := hstep 30 (by omega) b4CheckBins_1 h2
  have h0 := hstep 0 (by omega) b4CheckBins_0 h1
  simpa using h0


private lemma iAdd {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

private lemma iSub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x - g x) := hf.sub hg

private lemma seg_linear_bounds {s : B4Seg} {slo shi c : ℝ} {sloI shiI : Int}
    (hs : B4SegValid s)
    (hslo_eq : slo = (sloI : ℝ) / (b4GSc : ℝ))
    (hshi_eq : shi = (shiI : ℝ) / (b4GSc : ℝ))
    (hbin_lo : slo ≤ Real.log c / 2 ∨ s.2.2.2.1 + sloI ≤ b4LogALo)
    (hbin_hi : Real.log c / 2 ≤ shi)
    (hok_shi : b4SegOkForShi s shiI = true) :
    let G : ℝ := (b4GSc : ℝ)
    let a : ℝ := (s.1 : ℝ) / G
    let b : ℝ := (s.2.1 : ℝ) / G
    let gL0 := s.2.2.1
    let gL1 := s.2.2.2.1
    let gH1 := s.2.2.2.2.1
    let blC := s.2.2.2.2.2.1
    let alCB := s.2.2.2.2.2.2.1
    let bhR := s.2.2.2.2.2.2.2.1
    let ahB := s.2.2.2.2.2.2.2.2.1
    let y0hB := s.2.2.2.2.2.2.2.2.2.1
    let y1hB := s.2.2.2.2.2.2.2.2.2.2.1
    let y0l := gL0 + sloI
    let y1l := gL1 + sloI
    let al := if y1l ≤ b4LogALo then b4LogALo else if y0l ≥ b4LogBLo then b4LogBLo else if y0l ≥ b4LogAHi && y1l ≤ b4LogBLo then alCB + sloI else min (max y0l b4LogALo) b4LogBLo
    let bl := if y1l ≤ b4LogALo then 0 else if y0l ≥ b4LogBLo then 0 else if y0l ≥ b4LogAHi && y1l ≤ b4LogBLo then blC else 0
    let y0h := y0hB + shiI
    let y1h := y1hB + shiI
    let ah := if y1h ≤ b4LogAHi then b4LogAHi else if y0h ≥ b4LogBHi then b4LogBHi else if y0h ≥ b4LogAHi && y1h ≤ b4LogBHi then ahB + shiI else min (max (gH1 + shiI) b4LogAHi) b4LogBHi
    let bh := if y1h ≤ b4LogAHi then 0 else if y0h ≥ b4LogBHi then 0 else if y0h ≥ b4LogAHi && y1h ≤ b4LogBHi then bhR else 0
    ∀ t ∈ Icc a b,
      (al : ℝ) / G + ((bl : ℝ) / G) * t ≤ b4Clamped c t ∧
      b4Clamped c t ≤ (ah : ℝ) / G + ((bh : ℝ) / G) * t := by
  intro G a b gL0 gL1 gH1 blC alCB bhR ahB y0hB y1hB y0l y1l al bl y0h y1h ah bh t ht
  have hG : 0 < G := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  have hA := b4LogA_sound
  have hB := b4LogB_sound
  unfold B4SegValid at hs
  obtain ⟨ha0, hab, hgL0, hgL1, hgH1, hch, htg, hca, hcb, hy0h, hy1h, _⟩ := hs
  have ht0 : 0 ≤ t := ha0.trans ht.1
  have hmono_a : Real.log (invMillsNorm a) ≤ Real.log (invMillsNorm t) :=
    log_invMillsNorm_monotoneOn_Ici ha0 ht0 ht.1
  have hmono_b : Real.log (invMillsNorm t) ≤ Real.log (invMillsNorm b) :=
    log_invMillsNorm_monotoneOn_Ici ht0 (ha0.trans hab.le) ht.2
  constructor
  ·
    dsimp only [al, bl]
    by_cases hc1 : y1l ≤ b4LogALo
    · simp only [hc1, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
      exact hA.1.trans (b4Clamped_ge_logA c t)
    · have hlo : slo ≤ Real.log c / 2 := hbin_lo.resolve_right hc1
      simp only [hc1, ↓reduceIte]
      by_cases hc2 : y0l ≥ b4LogBLo
      · simp only [hc2, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
        unfold b4Clamped
        refine le_min hB.1 (le_trans ?_ (le_max_right _ _))
        have h2R : (b4LogBLo : ℝ) / G ≤ (y0l : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hc2) hG.le
        have hy0_eq : (y0l : ℝ) / G = (gL0 : ℝ) / G + slo := by
          dsimp only [y0l]; rw [hslo_eq, Int.cast_add, add_div]
        linarith only [h2R, hy0_eq, hgL0, hmono_a, hlo]
      · simp only [hc2, ↓reduceIte]
        by_cases hc3 : (decide (y0l ≥ b4LogAHi) && decide (y1l ≤ b4LogBLo)) = true
        · have hc3' : (y0l ≥ b4LogAHi && y1l ≤ b4LogBLo) = true := by simpa using hc3
          simp only [hc3', ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
          have hal_eq : ((alCB + sloI : Int) : ℝ) / G = (alCB : ℝ) / G + slo := by
            rw [hslo_eq, Int.cast_add, add_div]
          rw [hal_eq]
          unfold b4Clamped
          refine le_min ?_ (le_trans ?_ (le_max_right _ _))
          ·
            have hy0_lt : y0l ≤ b4LogBLo := le_of_not_ge hc2
            have hy0R : (gL0 : ℝ) / G + slo ≤ (b4LogBLo : ℝ) / G := by
              have h1 : (y0l : ℝ) / G ≤ (b4LogBLo : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hy0_lt) hG.le
              have heq : (y0l : ℝ) / G = (gL0 : ℝ) / G + slo := by dsimp only [y0l]; rw [hslo_eq, Int.cast_add, add_div]
              linarith only [h1, heq]
            have hy1R : (gL1 : ℝ) / G + slo ≤ (b4LogBLo : ℝ) / G := by
              have h1 : (y1l : ℝ) / G ≤ (b4LogBLo : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hc3.2) hG.le
              have heq : (y1l : ℝ) / G = (gL1 : ℝ) / G + slo := by dsimp only [y1l]; rw [hslo_eq, Int.cast_add, add_div]
              linarith only [h1, heq]
            have ha_le : (alCB : ℝ) / G + slo + ((blC : ℝ) / G) * a ≤ Real.log 2 := by
              linarith only [hca, hy0R, hB.1]
            have hb_le : (alCB : ℝ) / G + slo + ((blC : ℝ) / G) * b ≤ Real.log 2 := by
              linarith only [hcb, hy1R, hB.1]
            rcases le_or_gt 0 ((blC : ℝ) / G) with hbl | hbl
            · have := mul_le_mul_of_nonneg_left ht.2 hbl; linarith only [this, hb_le]
            · have := mul_le_mul_of_nonpos_left ht.1 hbl.le; linarith only [this, ha_le]
          · have hct := hch t ht
            linarith only [hct, hlo]
        · have hc3' : (y0l ≥ b4LogAHi && y1l ≤ b4LogBLo) = false := by
            simpa using Bool.eq_false_iff.mpr hc3
          simp only [hc3', Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
          rw [Int.cast_min, Int.cast_max, ← min_div_div_right hG.le, ← max_div_div_right hG.le]
          unfold b4Clamped
          refine le_min ((min_le_right _ _).trans hB.1)
            ((min_le_left _ _).trans (max_le (le_trans ?_ (le_max_right _ _)) (le_trans hA.1 (le_max_left _ _))))
          have hy0_eq : (y0l : ℝ) / G = (gL0 : ℝ) / G + slo := by
            dsimp only [y0l]; rw [hslo_eq, Int.cast_add, add_div]
          linarith only [hy0_eq, hgL0, hmono_a, hlo]
  ·
    dsimp only [ah, bh]
    unfold b4SegOkForShi at hok_shi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok_shi
    by_cases hc1 : y1h ≤ b4LogAHi
    · simp only [hc1, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
      have hbh_nn : 0 ≤ bhR := by
        rcases hok_shi with h | ⟨hlt, _⟩
        · exact h
        · exfalso; exact not_lt_of_ge hc1 hlt
      have hbhR : (0 : ℝ) ≤ (bhR : ℝ) / G := div_nonneg (by exact_mod_cast hbh_nn) hG.le
      have htg_t := htg t ht
      have htb := mul_le_mul_of_nonneg_left ht.2 hbhR
      have hy1_eq : (y1h : ℝ) / G = (y1hB : ℝ) / G + shi := by
        dsimp only [y1h]; rw [hshi_eq, Int.cast_add, add_div]
      have hy1_le : (y1h : ℝ) / G ≤ (b4LogAHi : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hc1) hG.le
      unfold b4Clamped
      exact (min_le_right _ _).trans (max_le hA.2 (by linarith only [htg_t, htb, hy1h, hy1_eq, hy1_le, hbin_hi]))
    · simp only [hc1, ↓reduceIte]
      by_cases hc2 : y0h ≥ b4LogBHi
      · simp only [hc2, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
        exact (b4Clamped_le_logB c t).trans hB.2
      · simp only [hc2, ↓reduceIte]
        by_cases hc3 : (decide (y0h ≥ b4LogAHi) && decide (y1h ≤ b4LogBHi)) = true
        · have hc3' : (y0h ≥ b4LogAHi && y1h ≤ b4LogBHi) = true := by simpa using hc3
          simp only [hc3', ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
          have hah_eq : ((ahB + shiI : Int) : ℝ) / G = (ahB : ℝ) / G + shi := by
            rw [hshi_eq, Int.cast_add, add_div]
          rw [hah_eq]
          unfold b4Clamped
          refine (min_le_right _ _).trans (max_le ?_ ?_)
          ·
            have ha_ge : (b4LogAHi : ℝ) / G ≤ (ahB : ℝ) / G + shi + ((bhR : ℝ) / G) * a := by
              have h1 : (b4LogAHi : ℝ) / G ≤ (y0h : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hc3.1) hG.le
              have heq : (y0h : ℝ) / G = (y0hB : ℝ) / G + shi := by dsimp only [y0h]; rw [hshi_eq, Int.cast_add, add_div]
              linarith only [h1, heq, hy0h]
            have hb_ge : (b4LogAHi : ℝ) / G ≤ (ahB : ℝ) / G + shi + ((bhR : ℝ) / G) * b := by
              rcases hok_shi with hnn | ⟨_, hfb⟩
              · have hbhR : (0 : ℝ) ≤ (bhR : ℝ) / G := div_nonneg (by exact_mod_cast hnn) hG.le
                have := mul_le_mul_of_nonneg_left hab.le hbhR
                linarith only [ha_ge, this]
              · have hfbR : (b4LogAHi : ℝ) / G ≤ ((ahB + b4Fdiv (bhR * s.2.1) b4GSc + shiI : Int) : ℝ) / G :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hfb) hG.le
                have hfd := b4Fdiv_le (bhR * s.2.1) b4GSc hGi
                have hfdR : (b4Fdiv (bhR * s.2.1) b4GSc : ℝ) / G ≤ ((bhR : ℝ) / G) * b := by
                  dsimp only [b]; rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
                  have h3 := (le_div_iff₀ hG).mp hfd; push_cast at h3
                  have hm := mul_le_mul_of_nonneg_right h3 hG.le
                  have hL : (b4Fdiv (bhR * s.2.1) b4GSc : ℝ) * (G * G) =
                      (b4Fdiv (bhR * s.2.1) b4GSc : ℝ) * G * G := by ring
                  linarith only [hm, hL]
                have hsum : ((ahB + b4Fdiv (bhR * s.2.1) b4GSc + shiI : Int) : ℝ) / G =
                    (ahB : ℝ) / G + (b4Fdiv (bhR * s.2.1) b4GSc : ℝ) / G + shi := by
                  rw [hshi_eq]; push_cast; ring
                linarith only [hfbR, hsum, hfdR]
            have hlin : (b4LogAHi : ℝ) / G ≤ (ahB : ℝ) / G + shi + ((bhR : ℝ) / G) * t := by
              rcases le_or_gt 0 ((bhR : ℝ) / G) with hbh | hbh
              · have := mul_le_mul_of_nonneg_left ht.1 hbh; linarith only [this, ha_ge]
              · have := mul_le_mul_of_nonpos_left ht.2 hbh.le; linarith only [this, hb_ge]
            exact hA.2.trans hlin
          · have htg_t := htg t ht
            linarith only [htg_t, hbin_hi]
        · have hc3' : (y0h ≥ b4LogAHi && y1h ≤ b4LogBHi) = false := by
            simpa using Bool.eq_false_iff.mpr hc3
          simp only [hc3', Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
          rw [Int.cast_min, Int.cast_max, ← min_div_div_right hG.le, ← max_div_div_right hG.le]
          unfold b4Clamped
          refine le_min
            ((min_le_right _ _).trans (max_le (le_trans hA.2 (le_max_right _ _)) (le_trans ?_ (le_max_left _ _))))
            ((min_le_left _ _).trans hB.2)
          have heq : ((gH1 + shiI : Int) : ℝ) / G = (gH1 : ℝ) / G + shi := by
            rw [hshi_eq, Int.cast_add, add_div]
          linarith only [heq, hgH1, hmono_b, hbin_hi]

private def B4AccValid (c : ℝ) (s : B4Acc) : Prop :=
  let G : ℝ := (b4GSc : ℝ)
  let a : ℝ := (s.1 : ℝ) / G
  let b : ℝ := (s.2.1 : ℝ) / G
  let al := s.2.2.1
  let bl := s.2.2.2.1
  let ah := s.2.2.2.2.1
  let bh := s.2.2.2.2.2.1
  let m0 := s.2.2.2.2.2.2.1
  let m1 := s.2.2.2.2.2.2.2.1
  let m2 := s.2.2.2.2.2.2.2.2
  0 ≤ a ∧ a < b ∧
  (∀ t ∈ Icc a b, (al : ℝ) / G + ((bl : ℝ) / G) * t ≤ b4Clamped c t ∧
                  b4Clamped c t ≤ (ah : ℝ) / G + ((bh : ℝ) / G) * t) ∧
  ((m0.1 : ℝ) / G ≤ 2 * ∫ t in a..b, stdGaussPdf t ∧
   2 * ∫ t in a..b, stdGaussPdf t ≤ (m0.2 : ℝ) / G) ∧
  ((m1.1 : ℝ) / G ≤ 2 * ∫ t in a..b, t * stdGaussPdf t ∧
   2 * ∫ t in a..b, t * stdGaussPdf t ≤ (m1.2 : ℝ) / G) ∧
  ((m2.1 : ℝ) / G ≤ 2 * ∫ t in a..b, t ^ 2 * stdGaussPdf t ∧
   2 * ∫ t in a..b, t ^ 2 * stdGaussPdf t ≤ (m2.2 : ℝ) / G)

private lemma b4Pass1Aux_sound (sloI shiI : Int) (c : ℝ)
    (hbin_hi : Real.log c / 2 ≤ (shiI : ℝ) / (b4GSc : ℝ)) :
    ∀ (segs : List B4Seg) (cur : Int) (f0l f0h f2l f2h : Int) (acc : List B4Acc),
      b4CheckSegChain cur segs = true →
      (∀ s ∈ segs, B4SegValid s) →
      (∀ s ∈ segs, b4SegOkForShi s shiI = true) →
      ((sloI : ℝ) / (b4GSc : ℝ) ≤ Real.log c / 2 ∨ sloI = -10 * b4GSc) →
      (∀ a ∈ acc, B4AccValid c a) →
      let res := b4Pass1Aux sloI shiI f0l f0h f2l f2h acc segs
      let G : ℝ := (b4GSc : ℝ)
      let I0 := 2 * ∫ t in ((cur : ℝ) / G)..(6 : ℝ), b4Clamped c t * stdGaussPdf t
      let I2 := 2 * ∫ t in ((cur : ℝ) / G)..(6 : ℝ), b4Clamped c t * hermite2 t * stdGaussPdf t
      (res.1 : ℝ) / G - (f0l : ℝ) / G ≤ I0 ∧
      I0 ≤ (res.2.1 : ℝ) / G - (f0h : ℝ) / G ∧
      (res.2.2.1 : ℝ) / G - (f2l : ℝ) / G ≤ I2 ∧
      I2 ≤ (res.2.2.2.1 : ℝ) / G - (f2h : ℝ) / G ∧
      (∀ a ∈ res.2.2.2.2, B4AccValid c a) ∧
      (∀ μ : ℝ,
        (res.2.2.2.2.map fun a => 2 * ∫ t in ((a.1 : ℝ) / G)..((a.2.1 : ℝ) / G), (b4Clamped c t - μ) ^ 2 * stdGaussPdf t).sum =
          (acc.map fun a => 2 * ∫ t in ((a.1 : ℝ) / G)..((a.2.1 : ℝ) / G), (b4Clamped c t - μ) ^ 2 * stdGaussPdf t).sum +
          2 * ∫ t in ((cur : ℝ) / G)..(6 : ℝ), (b4Clamped c t - μ) ^ 2 * stdGaussPdf t) := by
  intro segs
  induction segs with
  | nil =>
    intro cur f0l f0h f2l f2h acc hch _ _ _ hacc
    simp only [b4CheckSegChain, decide_eq_true_eq, beq_iff_eq] at hch
    have h6 : (cur : ℝ) / (b4GSc : ℝ) = 6 := by
      rw [hch]; unfold b4GSc; push_cast; norm_num
    refine ⟨by simp [b4Pass1Aux, h6], by simp [b4Pass1Aux, h6],
            by simp [b4Pass1Aux, h6], by simp [b4Pass1Aux, h6],
            hacc, fun μ => by simp [b4Pass1Aux, h6]⟩
  | cons s rest ih =>
    intro cur f0l f0h f2l f2h acc hch hval hshi hlo hacc
    have hG : (0 : ℝ) < (b4GSc : ℝ) := b4GSc_pos
    simp only [b4CheckSegChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
    obtain ⟨⟨hcur, hneg10⟩, hch_rest⟩ := hch
    have hs_val := hval s (List.mem_cons_self ..)
    have hs_shi := hshi s (List.mem_cons_self ..)
    have hlo_s : (sloI : ℝ) / (b4GSc : ℝ) ≤ Real.log c / 2 ∨ s.2.2.2.1 + sloI ≤ b4LogALo := by
      rcases hlo with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; exact hneg10)
    have hlin := seg_linear_bounds hs_val rfl rfl hlo_s hbin_hi hs_shi
    dsimp only at hlin
    set a := s.1; set b := s.2.1
    set aR : ℝ := (a : ℝ) / (b4GSc : ℝ); set bR : ℝ := (b : ℝ) / (b4GSc : ℝ)
    set gL0 := s.2.2.1; set gL1 := s.2.2.2.1; set gH1 := s.2.2.2.2.1
    set blC := s.2.2.2.2.2.1; set alCB := s.2.2.2.2.2.2.1
    set bhR := s.2.2.2.2.2.2.2.1; set ahB := s.2.2.2.2.2.2.2.2.1
    set y0hB := s.2.2.2.2.2.2.2.2.2.1; set y1hB := s.2.2.2.2.2.2.2.2.2.2.1
    set m0 := s.2.2.2.2.2.2.2.2.2.2.2.1; set m1 := s.2.2.2.2.2.2.2.2.2.2.2.2.1
    set m2 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1; set w0 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    set w1 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; set le1 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    set y0l := gL0 + sloI; set y1l := gL1 + sloI
    set al := if y1l ≤ b4LogALo then b4LogALo else if y0l ≥ b4LogBLo then b4LogBLo else if y0l ≥ b4LogAHi && y1l ≤ b4LogBLo then alCB + sloI else min (max y0l b4LogALo) b4LogBLo
    set bl := if y1l ≤ b4LogALo then 0 else if y0l ≥ b4LogBLo then 0 else if y0l ≥ b4LogAHi && y1l ≤ b4LogBLo then blC else 0
    set y0h := y0hB + shiI; set y1h := y1hB + shiI
    set ah := if y1h ≤ b4LogAHi then b4LogAHi else if y0h ≥ b4LogBHi then b4LogBHi else if y0h ≥ b4LogAHi && y1h ≤ b4LogBHi then ahB + shiI else min (max (gH1 + shiI) b4LogAHi) b4LogBHi
    set bh := if y1h ≤ b4LogAHi then 0 else if y0h ≥ b4LogBHi then 0 else if y0h ≥ b4LogAHi && y1h ≤ b4LogBHi then bhR else 0
    have hacc_new : B4AccValid c (a, b, al, bl, ah, bh, m0, m1, m2) :=
      ⟨hs_val.1, hs_val.2.1, hlin, hs_val.2.2.2.2.2.2.2.2.2.2.2.1,
       hs_val.2.2.2.2.2.2.2.2.2.2.2.2.1, hs_val.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    set f0l' := f0l + b4MulIvLo al m0.1 m0.2 + b4MulIvLo bl m1.1 m1.2
    set f0h' := f0h + b4MulIvHi ah m0.1 m0.2 + b4MulIvHi bh m1.1 m1.2
    set f2l' := if le1 then f2l + b4MulIvLo ah w0.1 w0.2 + b4MulIvLo bh w1.1 w1.2 else f2l + b4MulIvLo al w0.1 w0.2 + b4MulIvLo bl w1.1 w1.2
    set f2h' := if le1 then f2h + b4MulIvHi al w0.1 w0.2 + b4MulIvHi bl w1.1 w1.2 else f2h + b4MulIvHi ah w0.1 w0.2 + b4MulIvHi bh w1.1 w1.2
    have hrec := ih b f0l' f0h' f2l' f2h' ((a, b, al, bl, ah, bh, m0, m1, m2) :: acc) hch_rest
      (fun x hx => hval x (List.mem_cons_of_mem _ hx))
      (fun x hx => hshi x (List.mem_cons_of_mem _ hx)) hlo
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem; exact hacc_new; exact hacc x hmem)
    have hab : aR ≤ bR := hs_val.2.1.le
    have hcz := b4Clamped_continuous c
    have hh2_cont : Continuous hermite2 := by unfold hermite2; fun_prop
    have hi_z : IntervalIntegrable (fun t => b4Clamped c t * stdGaussPdf t) volume aR bR :=
      (hcz.mul stdGaussPdf_continuous).intervalIntegrable aR bR
    have hi_z2 : IntervalIntegrable (fun t => b4Clamped c t * hermite2 t * stdGaussPdf t) volume aR bR :=
      ((hcz.mul hh2_cont).mul stdGaussPdf_continuous).intervalIntegrable aR bR
    have hi_lin : ∀ p q : ℝ, IntervalIntegrable (fun t => (p + q * t) * stdGaussPdf t) volume aR bR :=
      fun p q => (((continuous_const.add (continuous_const.mul continuous_id)).mul stdGaussPdf_continuous)).intervalIntegrable aR bR
    have hi_lin_eq : ∀ p q : ℝ, 2 * ∫ t in aR..bR, (p + q * t) * stdGaussPdf t =
        p * (2 * ∫ t in aR..bR, stdGaussPdf t) + q * (2 * ∫ t in aR..bR, t * stdGaussPdf t) := by
      intro p q
      have h1 : (fun t => (p + q * t) * stdGaussPdf t) =
          fun t => p * stdGaussPdf t + q * (t * stdGaussPdf t) := by ext t; ring
      have hia : IntervalIntegrable (fun t => p * stdGaussPdf t) volume aR bR :=
        (continuous_const.mul stdGaussPdf_continuous).intervalIntegrable aR bR
      have hib : IntervalIntegrable (fun t => q * (t * stdGaussPdf t)) volume aR bR :=
        (continuous_const.mul (continuous_id.mul stdGaussPdf_continuous)).intervalIntegrable aR bR
      rw [h1, intervalIntegral.integral_add hia hib,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hi_lin2_eq : ∀ p q : ℝ, 2 * ∫ t in aR..bR, (p + q * t) * hermite2 t * stdGaussPdf t =
        p * (2 * ∫ t in aR..bR, hermite2 t * stdGaussPdf t) +
        q * (2 * ∫ t in aR..bR, t * hermite2 t * stdGaussPdf t) := by
      intro p q
      have h1 : (fun t => (p + q * t) * hermite2 t * stdGaussPdf t) =
          fun t => p * (hermite2 t * stdGaussPdf t) + q * (t * hermite2 t * stdGaussPdf t) := by ext t; ring
      have hia : IntervalIntegrable (fun t => p * (hermite2 t * stdGaussPdf t)) volume aR bR :=
        (continuous_const.mul (hh2_cont.mul stdGaussPdf_continuous)).intervalIntegrable aR bR
      have hib : IntervalIntegrable (fun t => q * (t * hermite2 t * stdGaussPdf t)) volume aR bR :=
        (continuous_const.mul ((continuous_id.mul hh2_cont).mul stdGaussPdf_continuous)).intervalIntegrable aR bR
      rw [h1, intervalIntegral.integral_add hia hib,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hstep_f0L : ((f0l' : ℝ) / (b4GSc : ℝ)) - ((f0l : ℝ) / (b4GSc : ℝ)) ≤
        2 * ∫ t in aR..bR, b4Clamped c t * stdGaussPdf t := by
      have hm0 := hs_val.2.2.2.2.2.2.2.2.2.2.2.1
      have hm1 := hs_val.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h1 := b4MulIvLo_sound al m0.1 m0.2 hm0.1 hm0.2
      have h2 := b4MulIvLo_sound bl m1.1 m1.2 hm1.1 hm1.2
      have hint_le : 2 * ∫ t in aR..bR, ((al : ℝ) / (b4GSc : ℝ) + ((bl : ℝ) / (b4GSc : ℝ)) * t) * stdGaussPdf t ≤
          2 * ∫ t in aR..bR, b4Clamped c t * stdGaussPdf t := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab (hi_lin _ _) hi_z fun t ht => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (hlin t ht).1 (stdGaussPdf_pos t).le
      rw [hi_lin_eq] at hint_le
      have hdif : (f0l' : ℝ) / (b4GSc : ℝ) - (f0l : ℝ) / (b4GSc : ℝ) =
          (b4MulIvLo al m0.1 m0.2 : ℝ) / (b4GSc : ℝ) + (b4MulIvLo bl m1.1 m1.2 : ℝ) / (b4GSc : ℝ) := by
        dsimp only [f0l']; push_cast; ring
      linarith only [hdif, h1, h2, hint_le]
    have hstep_f0H : 2 * ∫ t in aR..bR, b4Clamped c t * stdGaussPdf t ≤
        ((f0h' : ℝ) / (b4GSc : ℝ)) - ((f0h : ℝ) / (b4GSc : ℝ)) := by
      have hm0 := hs_val.2.2.2.2.2.2.2.2.2.2.2.1
      have hm1 := hs_val.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h1 := b4MulIvHi_sound ah m0.1 m0.2 hm0.1 hm0.2
      have h2 := b4MulIvHi_sound bh m1.1 m1.2 hm1.1 hm1.2
      have hint_le : 2 * ∫ t in aR..bR, b4Clamped c t * stdGaussPdf t ≤
          2 * ∫ t in aR..bR, ((ah : ℝ) / (b4GSc : ℝ) + ((bh : ℝ) / (b4GSc : ℝ)) * t) * stdGaussPdf t := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab hi_z (hi_lin _ _) fun t ht => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (hlin t ht).2 (stdGaussPdf_pos t).le
      rw [hi_lin_eq] at hint_le
      have hdif : (f0h' : ℝ) / (b4GSc : ℝ) - (f0h : ℝ) / (b4GSc : ℝ) =
          (b4MulIvHi ah m0.1 m0.2 : ℝ) / (b4GSc : ℝ) + (b4MulIvHi bh m1.1 m1.2 : ℝ) / (b4GSc : ℝ) := by
        dsimp only [f0h']; push_cast; ring
      linarith only [hdif, h1, h2, hint_le]
    have hw0 := hs_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hw1 := hs_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hstep_f2 : ((f2l' : ℝ) / (b4GSc : ℝ)) - ((f2l : ℝ) / (b4GSc : ℝ)) ≤
        2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t ∧
        2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t ≤
        ((f2h' : ℝ) / (b4GSc : ℝ)) - ((f2h : ℝ) / (b4GSc : ℝ)) := by
      have hi_lin2 : ∀ p q : ℝ, IntervalIntegrable (fun t => (p + q * t) * hermite2 t * stdGaussPdf t) volume aR bR :=
        fun p q => ((((continuous_const.add (continuous_const.mul continuous_id)).mul hh2_cont).mul stdGaussPdf_continuous)).intervalIntegrable aR bR
      cases hle : le1 with
      | true =>
        have hb1 : bR ≤ 1 := hs_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hle
        have hh2_np : ∀ t ∈ Icc aR bR, hermite2 t ≤ 0 := fun t ht => by
          unfold hermite2
          refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)
          have h0t : 0 ≤ t := hs_val.1.trans ht.1
          have ht1 : t ≤ 1 := ht.2.trans hb1
          nlinarith only [h0t, ht1]
        constructor
        · have h1 := b4MulIvLo_sound ah w0.1 w0.2 hw0.1 hw0.2
          have h2 := b4MulIvLo_sound bh w1.1 w1.2 hw1.1 hw1.2
          have hint_le : 2 * ∫ t in aR..bR, ((ah : ℝ) / (b4GSc : ℝ) + ((bh : ℝ) / (b4GSc : ℝ)) * t) * hermite2 t * stdGaussPdf t ≤
              2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab (hi_lin2 _ _) hi_z2 fun t ht => ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right (hlin t ht).2 (hh2_np t ht)) (stdGaussPdf_pos t).le
          rw [hi_lin2_eq] at hint_le
          have hdif : (f2l' : ℝ) / (b4GSc : ℝ) - (f2l : ℝ) / (b4GSc : ℝ) =
              (b4MulIvLo ah w0.1 w0.2 : ℝ) / (b4GSc : ℝ) + (b4MulIvLo bh w1.1 w1.2 : ℝ) / (b4GSc : ℝ) := by
            dsimp only [f2l']; rw [hle]; simp only [↓reduceIte]; push_cast; ring
          linarith only [hdif, h1, h2, hint_le]
        · have h1 := b4MulIvHi_sound al w0.1 w0.2 hw0.1 hw0.2
          have h2 := b4MulIvHi_sound bl w1.1 w1.2 hw1.1 hw1.2
          have hint_le : 2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t ≤
              2 * ∫ t in aR..bR, ((al : ℝ) / (b4GSc : ℝ) + ((bl : ℝ) / (b4GSc : ℝ)) * t) * hermite2 t * stdGaussPdf t := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab hi_z2 (hi_lin2 _ _) fun t ht => ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right (hlin t ht).1 (hh2_np t ht)) (stdGaussPdf_pos t).le
          rw [hi_lin2_eq] at hint_le
          have hdif : (f2h' : ℝ) / (b4GSc : ℝ) - (f2h : ℝ) / (b4GSc : ℝ) =
              (b4MulIvHi al w0.1 w0.2 : ℝ) / (b4GSc : ℝ) + (b4MulIvHi bl w1.1 w1.2 : ℝ) / (b4GSc : ℝ) := by
            dsimp only [f2h']; rw [hle]; simp only [↓reduceIte]; push_cast; ring
          linarith only [hdif, h1, h2, hint_le]
      | false =>
        have ha1 : 1 ≤ aR := hs_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hle
        have hh2_nn : ∀ t ∈ Icc aR bR, 0 ≤ hermite2 t := fun t ht => by
          unfold hermite2
          refine div_nonneg ?_ (Real.sqrt_nonneg _)
          have h1t : 1 ≤ t := ha1.trans ht.1
          nlinarith only [h1t]
        constructor
        · have h1 := b4MulIvLo_sound al w0.1 w0.2 hw0.1 hw0.2
          have h2 := b4MulIvLo_sound bl w1.1 w1.2 hw1.1 hw1.2
          have hint_le : 2 * ∫ t in aR..bR, ((al : ℝ) / (b4GSc : ℝ) + ((bl : ℝ) / (b4GSc : ℝ)) * t) * hermite2 t * stdGaussPdf t ≤
              2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab (hi_lin2 _ _) hi_z2 fun t ht => ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlin t ht).1 (hh2_nn t ht)) (stdGaussPdf_pos t).le
          rw [hi_lin2_eq] at hint_le
          have hdif : (f2l' : ℝ) / (b4GSc : ℝ) - (f2l : ℝ) / (b4GSc : ℝ) =
              (b4MulIvLo al w0.1 w0.2 : ℝ) / (b4GSc : ℝ) + (b4MulIvLo bl w1.1 w1.2 : ℝ) / (b4GSc : ℝ) := by
            dsimp only [f2l']; rw [hle]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
          linarith only [hdif, h1, h2, hint_le]
        · have h1 := b4MulIvHi_sound ah w0.1 w0.2 hw0.1 hw0.2
          have h2 := b4MulIvHi_sound bh w1.1 w1.2 hw1.1 hw1.2
          have hint_le : 2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t ≤
              2 * ∫ t in aR..bR, ((ah : ℝ) / (b4GSc : ℝ) + ((bh : ℝ) / (b4GSc : ℝ)) * t) * hermite2 t * stdGaussPdf t := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab hi_z2 (hi_lin2 _ _) fun t ht => ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlin t ht).2 (hh2_nn t ht)) (stdGaussPdf_pos t).le
          rw [hi_lin2_eq] at hint_le
          have hdif : (f2h' : ℝ) / (b4GSc : ℝ) - (f2h : ℝ) / (b4GSc : ℝ) =
              (b4MulIvHi ah w0.1 w0.2 : ℝ) / (b4GSc : ℝ) + (b4MulIvHi bh w1.1 w1.2 : ℝ) / (b4GSc : ℝ) := by
            dsimp only [f2h']; rw [hle]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
          linarith only [hdif, h1, h2, hint_le]
    have hsplit0 : 2 * ∫ t in aR..(6 : ℝ), b4Clamped c t * stdGaussPdf t =
        (2 * ∫ t in aR..bR, b4Clamped c t * stdGaussPdf t) +
        (2 * ∫ t in bR..(6 : ℝ), b4Clamped c t * stdGaussPdf t) := by
      have hi1 : IntervalIntegrable (fun t => b4Clamped c t * stdGaussPdf t) volume aR bR :=
        (hcz.mul stdGaussPdf_continuous).intervalIntegrable aR bR
      have hi2 : IntervalIntegrable (fun t => b4Clamped c t * stdGaussPdf t) volume bR 6 :=
        (hcz.mul stdGaussPdf_continuous).intervalIntegrable bR 6
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hsplit2 : 2 * ∫ t in aR..(6 : ℝ), b4Clamped c t * hermite2 t * stdGaussPdf t =
        (2 * ∫ t in aR..bR, b4Clamped c t * hermite2 t * stdGaussPdf t) +
        (2 * ∫ t in bR..(6 : ℝ), b4Clamped c t * hermite2 t * stdGaussPdf t) := by
      have hi1 : IntervalIntegrable (fun t => b4Clamped c t * hermite2 t * stdGaussPdf t) volume aR bR :=
        ((hcz.mul hh2_cont).mul stdGaussPdf_continuous).intervalIntegrable aR bR
      have hi2 : IntervalIntegrable (fun t => b4Clamped c t * hermite2 t * stdGaussPdf t) volume bR 6 :=
        ((hcz.mul hh2_cont).mul stdGaussPdf_continuous).intervalIntegrable bR 6
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hcur_eq : (cur : ℝ) / (b4GSc : ℝ) = aR := by dsimp only [aR]; rw [hcur]
    dsimp only [b4Pass1Aux] at hrec ⊢
    rw [hcur_eq, hsplit0, hsplit2]
    refine ⟨by linarith only [hstep_f0L, hrec.1], by linarith only [hstep_f0H, hrec.2.1],
            by linarith only [hstep_f2.1, hrec.2.2.1], by linarith only [hstep_f2.2, hrec.2.2.2.1],
            hrec.2.2.2.2.1, fun μ => ?_⟩
    have hrec_m := hrec.2.2.2.2.2 μ
    simp only [List.map_cons, List.sum_cons] at hrec_m
    have hsplit_sq : 2 * ∫ t in aR..(6 : ℝ), (b4Clamped c t - μ) ^ 2 * stdGaussPdf t =
        (2 * ∫ t in aR..bR, (b4Clamped c t - μ) ^ 2 * stdGaussPdf t) +
        (2 * ∫ t in bR..(6 : ℝ), (b4Clamped c t - μ) ^ 2 * stdGaussPdf t) := by
      have hc_sq : Continuous fun t => (b4Clamped c t - μ) ^ 2 * stdGaussPdf t :=
        ((hcz.sub continuous_const).pow 2).mul stdGaussPdf_continuous
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hc_sq.intervalIntegrable aR bR) (hc_sq.intervalIntegrable bR 6)]
    rw [hsplit_sq]; linarith only [hrec_m]

private lemma b4Pass2Step_sound (muI : Int) (c : ℝ) (a : B4Acc) (ha : B4AccValid c a) :
    let G : ℝ := (b4GSc : ℝ)
    let aR : ℝ := (a.1 : ℝ) / G
    let bR : ℝ := (a.2.1 : ℝ) / G
    let al := a.2.2.1; let bl := a.2.2.2.1
    let ah := a.2.2.2.2.1; let bh := a.2.2.2.2.2.1
    let m0 := a.2.2.2.2.2.2.1; let m1 := a.2.2.2.2.2.2.2.1; let m2 := a.2.2.2.2.2.2.2.2
    let contrib :=
      if al + b4Fdiv (bl * a.1) b4GSc ≥ muI && al + b4Fdiv (bl * a.2.1) b4GSc ≥ muI then
        let ae := al - muI
        let ae2 := b4Fdiv (ae * ae) b4GSc
        let ab2 := b4Fdiv (2 * ae * bl) b4GSc
        let b2 := b4Fdiv (bl * bl) b4GSc
        b4MulIvLo ae2 m0.1 m0.2 + (b4Imul (ab2, ab2 + 1) m1).1 + b4MulIvLo b2 m2.1 m2.2
      else if ah + b4Cdiv (bh * a.1) b4GSc ≤ muI && ah + b4Cdiv (bh * a.2.1) b4GSc ≤ muI then
        let ae := ah - muI
        let ae2 := b4Fdiv (ae * ae) b4GSc
        let ab2 := b4Fdiv (2 * ae * bh) b4GSc
        let b2 := b4Fdiv (bh * bh) b4GSc
        b4MulIvLo ae2 m0.1 m0.2 + (b4Imul (ab2, ab2 + 1) m1).1 + b4MulIvLo b2 m2.1 m2.2
      else 0
    (contrib : ℝ) / G ≤ 2 * ∫ t in aR..bR, (b4Clamped c t - (muI : ℝ) / G) ^ 2 * stdGaussPdf t := by
  intro G aR bR al bl ah bh m0 m1 m2 contrib
  have hG : 0 < G := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  obtain ⟨_, hab, hlin, hm0, hm1, hm2⟩ := ha
  have hcz := b4Clamped_continuous c
  have hquad_step : ∀ (p q : Int),
      (∀ t ∈ Icc aR bR, ((p : ℝ) / G + ((q : ℝ) / G) * t) ^ 2 ≤ (b4Clamped c t - (muI : ℝ) / G) ^ 2) →
      let p2 := b4Fdiv (p * p) b4GSc
      let pq2 := b4Fdiv (2 * p * q) b4GSc
      let q2 := b4Fdiv (q * q) b4GSc
      ((b4MulIvLo p2 m0.1 m0.2 + (b4Imul (pq2, pq2 + 1) m1).1 + b4MulIvLo q2 m2.1 m2.2 : Int) : ℝ) / G ≤
        2 * ∫ t in aR..bR, (b4Clamped c t - (muI : ℝ) / G) ^ 2 * stdGaussPdf t := by
    intro p q hsq p2 pq2 q2
    have hp2 : (p2 : ℝ) / G ≤ ((p : ℝ) / G) ^ 2 := by
      have h1 := b4Fdiv_le (p * p) b4GSc hGi
      rw [div_pow, div_le_div_iff₀ hG (sq_pos_of_pos hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (p2 : ℝ) * G ^ 2 = (p2 : ℝ) * G * G := by ring
      have hR : (p : ℝ) ^ 2 * G = (p : ℝ) * (p : ℝ) * G := by ring
      linarith only [hm, hL, hR]
    have hq2 : (q2 : ℝ) / G ≤ ((q : ℝ) / G) ^ 2 := by
      have h1 := b4Fdiv_le (q * q) b4GSc hGi
      rw [div_pow, div_le_div_iff₀ hG (sq_pos_of_pos hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (q2 : ℝ) * G ^ 2 = (q2 : ℝ) * G * G := by ring
      have hR : (q : ℝ) ^ 2 * G = (q : ℝ) * (q : ℝ) * G := by ring
      linarith only [hm, hL, hR]
    have hpqL : (pq2 : ℝ) / G ≤ 2 * ((p : ℝ) / G) * ((q : ℝ) / G) := by
      have h1 := b4Fdiv_le (2 * p * q) b4GSc hGi
      have hrew : 2 * ((p : ℝ) / G) * ((q : ℝ) / G) = (2 * (p : ℝ) * (q : ℝ)) / (G * G) := by ring
      rw [hrew, div_le_div_iff₀ hG (mul_pos hG hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (pq2 : ℝ) * (G * G) = (pq2 : ℝ) * G * G := by ring
      linarith only [hm, hL]
    have hpqH : 2 * ((p : ℝ) / G) * ((q : ℝ) / G) ≤ ((pq2 + 1 : Int) : ℝ) / G := by
      have hlt : 2 * p * q < (pq2 + 1) * b4GSc := by
        dsimp only [pq2]; unfold b4Fdiv
        have hadd := Int.fdiv_mul_add_fmod (2 * p * q) b4GSc
        have hmod := Int.fmod_lt_of_pos (2 * p * q) hGi
        nlinarith only [hadd, hmod]
      have hltR : 2 * (p : ℝ) * (q : ℝ) ≤ ((pq2 + 1 : Int) : ℝ) * G := by
        have : ((2 * p * q : Int) : ℝ) ≤ (((pq2 + 1) * b4GSc : Int) : ℝ) := by exact_mod_cast hlt.le
        push_cast at this ⊢; exact this
      have hrew : 2 * ((p : ℝ) / G) * ((q : ℝ) / G) = (2 * (p : ℝ) * (q : ℝ)) / (G * G) := by ring
      rw [hrew, div_le_div_iff₀ (mul_pos hG hG) hG]
      have hm := mul_le_mul_of_nonneg_right hltR hG.le
      have hR : ((pq2 + 1 : Int) : ℝ) * (G * G) = ((pq2 + 1 : Int) : ℝ) * G * G := by ring
      linarith only [hm, hR]
    have hI0_nn : 0 ≤ 2 * ∫ t in aR..bR, stdGaussPdf t :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun t _ => (stdGaussPdf_pos t).le)
    have hI2_nn : 0 ≤ 2 * ∫ t in aR..bR, t ^ 2 * stdGaussPdf t :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun t _ => mul_nonneg (sq_nonneg t) (stdGaussPdf_pos t).le)
    have ht0 := (b4MulIvLo_sound p2 m0.1 m0.2 hm0.1 hm0.2).trans (mul_le_mul_of_nonneg_right hp2 hI0_nn)
    have ht1 := (b4Imul_sound (pq2, pq2 + 1) m1 hpqL hpqH hm1.1 hm1.2).1
    have ht2 := (b4MulIvLo_sound q2 m2.1 m2.2 hm2.1 hm2.2).trans (mul_le_mul_of_nonneg_right hq2 hI2_nn)
    have hi_lhs : IntervalIntegrable (fun t => ((p : ℝ) / G + ((q : ℝ) / G) * t) ^ 2 * stdGaussPdf t) volume aR bR :=
      (((continuous_const.add (continuous_const.mul continuous_id)).pow 2).mul stdGaussPdf_continuous).intervalIntegrable aR bR
    have hi_rhs : IntervalIntegrable (fun t => (b4Clamped c t - (muI : ℝ) / G) ^ 2 * stdGaussPdf t) volume aR bR :=
      (((hcz.sub continuous_const).pow 2).mul stdGaussPdf_continuous).intervalIntegrable aR bR
    have hint_le : 2 * ∫ t in aR..bR, ((p : ℝ) / G + ((q : ℝ) / G) * t) ^ 2 * stdGaussPdf t ≤
        2 * ∫ t in aR..bR, (b4Clamped c t - (muI : ℝ) / G) ^ 2 * stdGaussPdf t :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le hi_lhs hi_rhs fun t ht =>
        mul_le_mul_of_nonneg_right (hsq t ht) (stdGaussPdf_pos t).le) (by norm_num)
    have hexp : 2 * ∫ t in aR..bR, ((p : ℝ) / G + ((q : ℝ) / G) * t) ^ 2 * stdGaussPdf t =
        ((p : ℝ) / G) ^ 2 * (2 * ∫ t in aR..bR, stdGaussPdf t) +
        2 * ((p : ℝ) / G) * ((q : ℝ) / G) * (2 * ∫ t in aR..bR, t * stdGaussPdf t) +
        ((q : ℝ) / G) ^ 2 * (2 * ∫ t in aR..bR, t ^ 2 * stdGaussPdf t) := by
      have hf : (fun t => ((p : ℝ) / G + ((q : ℝ) / G) * t) ^ 2 * stdGaussPdf t) =
          fun t => (((p : ℝ) / G) ^ 2 * stdGaussPdf t +
            (2 * ((p : ℝ) / G) * ((q : ℝ) / G)) * (t * stdGaussPdf t)) +
            ((q : ℝ) / G) ^ 2 * (t ^ 2 * stdGaussPdf t) := by ext t; ring
      have hia : IntervalIntegrable (fun t => ((p : ℝ) / G) ^ 2 * stdGaussPdf t) volume aR bR :=
        (continuous_const.mul stdGaussPdf_continuous).intervalIntegrable aR bR
      have hib : IntervalIntegrable (fun t => (2 * ((p : ℝ) / G) * ((q : ℝ) / G)) * (t * stdGaussPdf t)) volume aR bR :=
        (continuous_const.mul (continuous_id.mul stdGaussPdf_continuous)).intervalIntegrable aR bR
      have hic : IntervalIntegrable (fun t => ((q : ℝ) / G) ^ 2 * (t ^ 2 * stdGaussPdf t)) volume aR bR :=
        (continuous_const.mul ((continuous_pow 2).mul stdGaussPdf_continuous)).intervalIntegrable aR bR
      rw [hf, intervalIntegral.integral_add (hia.add hib) hic, intervalIntegral.integral_add hia hib,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hexp] at hint_le
    rw [Int.cast_add, Int.cast_add, add_div, add_div]
    linarith only [ht0, ht1, ht2, hint_le]
  dsimp only [contrib]
  by_cases hc1 : (al + b4Fdiv (bl * a.1) b4GSc ≥ muI && al + b4Fdiv (bl * a.2.1) b4GSc ≥ muI) = true
  · simp only [hc1, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    refine hquad_step (al - muI) bl fun t ht => ?_
    have hf_a : (b4Fdiv (bl * a.1) b4GSc : ℝ) / G ≤ ((bl : ℝ) / G) * aR := by
      have h1 := b4Fdiv_le (bl * a.1) b4GSc hGi
      dsimp only [aR]; rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (b4Fdiv (bl * a.1) b4GSc : ℝ) * (G * G) = (b4Fdiv (bl * a.1) b4GSc : ℝ) * G * G := by ring
      linarith only [hm, hL]
    have hf_b : (b4Fdiv (bl * a.2.1) b4GSc : ℝ) / G ≤ ((bl : ℝ) / G) * bR := by
      have h1 := b4Fdiv_le (bl * a.2.1) b4GSc hGi
      dsimp only [bR]; rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (b4Fdiv (bl * a.2.1) b4GSc : ℝ) * (G * G) = (b4Fdiv (bl * a.2.1) b4GSc : ℝ) * G * G := by ring
      linarith only [hm, hL]
    have hca : (muI : ℝ) / G ≤ (al : ℝ) / G + ((bl : ℝ) / G) * aR := by
      have h1 : (muI : ℝ) / G ≤ ((al + b4Fdiv (bl * a.1) b4GSc : Int) : ℝ) / G :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc1.1) hG.le
      rw [Int.cast_add, add_div] at h1; linarith only [h1, hf_a]
    have hcb : (muI : ℝ) / G ≤ (al : ℝ) / G + ((bl : ℝ) / G) * bR := by
      have h1 : (muI : ℝ) / G ≤ ((al + b4Fdiv (bl * a.2.1) b4GSc : Int) : ℝ) / G :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc1.2) hG.le
      rw [Int.cast_add, add_div] at h1; linarith only [h1, hf_b]
    have hnn : 0 ≤ ((al - muI : Int) : ℝ) / G + ((bl : ℝ) / G) * t := by
      rw [Int.cast_sub, sub_div]
      rcases le_or_gt 0 ((bl : ℝ) / G) with hbl | hbl
      · have := mul_le_mul_of_nonneg_left ht.1 hbl; linarith only [this, hca]
      · have := mul_le_mul_of_nonpos_left ht.2 hbl.le; linarith only [this, hcb]
    have hle : ((al - muI : Int) : ℝ) / G + ((bl : ℝ) / G) * t ≤ b4Clamped c t - (muI : ℝ) / G := by
      rw [Int.cast_sub, sub_div]; linarith only [(hlin t ht).1]
    exact pow_le_pow_left₀ hnn hle 2
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : (ah + b4Cdiv (bh * a.1) b4GSc ≤ muI && ah + b4Cdiv (bh * a.2.1) b4GSc ≤ muI) = true
    · simp only [hc2, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      refine hquad_step (ah - muI) bh fun t ht => ?_
      have hc_a : ((bh : ℝ) / G) * aR ≤ (b4Cdiv (bh * a.1) b4GSc : ℝ) / G := by
        have h1 := le_b4Cdiv (bh * a.1) b4GSc hGi
        dsimp only [aR]; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hG hG) hG]
        have h3 := (div_le_iff₀ hG).mp h1; push_cast at h3
        have hm := mul_le_mul_of_nonneg_right h3 hG.le
        have hR : (b4Cdiv (bh * a.1) b4GSc : ℝ) * (G * G) = (b4Cdiv (bh * a.1) b4GSc : ℝ) * G * G := by ring
        linarith only [hm, hR]
      have hc_b : ((bh : ℝ) / G) * bR ≤ (b4Cdiv (bh * a.2.1) b4GSc : ℝ) / G := by
        have h1 := le_b4Cdiv (bh * a.2.1) b4GSc hGi
        dsimp only [bR]; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hG hG) hG]
        have h3 := (div_le_iff₀ hG).mp h1; push_cast at h3
        have hm := mul_le_mul_of_nonneg_right h3 hG.le
        have hR : (b4Cdiv (bh * a.2.1) b4GSc : ℝ) * (G * G) = (b4Cdiv (bh * a.2.1) b4GSc : ℝ) * G * G := by ring
        linarith only [hm, hR]
      have hca : (ah : ℝ) / G + ((bh : ℝ) / G) * aR ≤ (muI : ℝ) / G := by
        have h1 : ((ah + b4Cdiv (bh * a.1) b4GSc : Int) : ℝ) / G ≤ (muI : ℝ) / G :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc2.1) hG.le
        rw [Int.cast_add, add_div] at h1; linarith only [h1, hc_a]
      have hcb : (ah : ℝ) / G + ((bh : ℝ) / G) * bR ≤ (muI : ℝ) / G := by
        have h1 : ((ah + b4Cdiv (bh * a.2.1) b4GSc : Int) : ℝ) / G ≤ (muI : ℝ) / G :=
          div_le_div_of_nonneg_right (by exact_mod_cast hc2.2) hG.le
        rw [Int.cast_add, add_div] at h1; linarith only [h1, hc_b]
      have hnp : ((ah - muI : Int) : ℝ) / G + ((bh : ℝ) / G) * t ≤ 0 := by
        rw [Int.cast_sub, sub_div]
        rcases le_or_gt 0 ((bh : ℝ) / G) with hbh | hbh
        · have := mul_le_mul_of_nonneg_left ht.2 hbh; linarith only [this, hcb]
        · have := mul_le_mul_of_nonpos_left ht.1 hbh.le; linarith only [this, hca]
      have hge : b4Clamped c t - (muI : ℝ) / G ≤ ((ah - muI : Int) : ℝ) / G + ((bh : ℝ) / G) * t := by
        rw [Int.cast_sub, sub_div]; linarith only [(hlin t ht).2]
      have hneg_sq := pow_le_pow_left₀ (neg_nonneg.mpr hnp) (neg_le_neg hge) 2
      have he1 : (-(((ah - muI : Int) : ℝ) / G + ((bh : ℝ) / G) * t)) ^ 2 =
          (((ah - muI : Int) : ℝ) / G + ((bh : ℝ) / G) * t) ^ 2 := by ring
      have he2 : (-(b4Clamped c t - (muI : ℝ) / G)) ^ 2 = (b4Clamped c t - (muI : ℝ) / G) ^ 2 := by ring
      linarith only [hneg_sq, he1, he2]
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun t _ =>
        mul_nonneg (sq_nonneg _) (stdGaussPdf_pos t).le)

private lemma b4Pass2Aux_sound (muI : Int) (c : ℝ) :
    ∀ (xs : List B4Acc) (em2 : Int),
      (∀ a ∈ xs, B4AccValid c a) →
      ((b4Pass2Aux muI em2 xs : ℝ) - (em2 : ℝ)) / (b4GSc : ℝ) ≤
        (xs.map fun a => 2 * ∫ t in ((a.1 : ℝ) / (b4GSc : ℝ))..((a.2.1 : ℝ) / (b4GSc : ℝ)),
          (b4Clamped c t - (muI : ℝ) / (b4GSc : ℝ)) ^ 2 * stdGaussPdf t).sum := by
  intro xs
  induction xs with
  | nil => intro em2 _; simp [b4Pass2Aux]
  | cons a rest ih =>
    intro em2 hval
    have hstep := b4Pass2Step_sound muI c a (hval a (List.mem_cons_self ..))
    set contrib :=
      if a.2.2.1 + b4Fdiv (a.2.2.2.1 * a.1) b4GSc ≥ muI && a.2.2.1 + b4Fdiv (a.2.2.2.1 * a.2.1) b4GSc ≥ muI then
        let ae := a.2.2.1 - muI
        let ae2 := b4Fdiv (ae * ae) b4GSc
        let ab2 := b4Fdiv (2 * ae * a.2.2.2.1) b4GSc
        let b2 := b4Fdiv (a.2.2.2.1 * a.2.2.2.1) b4GSc
        b4MulIvLo ae2 a.2.2.2.2.2.2.1.1 a.2.2.2.2.2.2.1.2 +
          (b4Imul (ab2, ab2 + 1) a.2.2.2.2.2.2.2.1).1 +
          b4MulIvLo b2 a.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2
      else if a.2.2.2.2.1 + b4Cdiv (a.2.2.2.2.2.1 * a.1) b4GSc ≤ muI && a.2.2.2.2.1 + b4Cdiv (a.2.2.2.2.2.1 * a.2.1) b4GSc ≤ muI then
        let ae := a.2.2.2.2.1 - muI
        let ae2 := b4Fdiv (ae * ae) b4GSc
        let ab2 := b4Fdiv (2 * ae * a.2.2.2.2.2.1) b4GSc
        let b2 := b4Fdiv (a.2.2.2.2.2.1 * a.2.2.2.2.2.1) b4GSc
        b4MulIvLo ae2 a.2.2.2.2.2.2.1.1 a.2.2.2.2.2.2.1.2 +
          (b4Imul (ab2, ab2 + 1) a.2.2.2.2.2.2.2.1).1 +
          b4MulIvLo b2 a.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2
      else 0
    have hrec := ih (em2 + contrib) (fun x hx => hval x (List.mem_cons_of_mem _ hx))
    have hEq : b4Pass2Aux muI em2 (a :: rest) = b4Pass2Aux muI (em2 + contrib) rest := by
      conv_lhs => unfold b4Pass2Aux
      dsimp only [contrib]
      apply congrArg (fun x => b4Pass2Aux muI x rest)
      split_ifs <;> ring
    rw [hEq]
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ((b4Pass2Aux muI (em2 + contrib) rest : ℝ) - (em2 : ℝ)) / (b4GSc : ℝ) =
        (contrib : ℝ) / (b4GSc : ℝ) +
        ((b4Pass2Aux muI (em2 + contrib) rest : ℝ) - ((em2 + contrib : Int) : ℝ)) / (b4GSc : ℝ) := by
      push_cast; ring
    rw [hsplit]
    linarith only [hstep, hrec]

private lemma integral_even_split_6 {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hint : Integrable (fun x => f x * stdGaussPdf x)) :
    ∫ x : ℝ, f x * stdGaussPdf x =
      (2 * ∫ t in (0 : ℝ)..(6 : ℝ), f t * stdGaussPdf t) +
      (2 * ∫ t in Ioi (6 : ℝ), f t * stdGaussPdf t) := by
  have hsym : ∫ x : ℝ, f x * stdGaussPdf x = 2 * ∫ x in Ioi (0 : ℝ), f x * stdGaussPdf x := by
    have h := integral_comp_abs (f := fun x => f x * stdGaussPdf x)
    have heq : (fun x : ℝ => f |x| * stdGaussPdf |x|) = fun x => f x * stdGaussPdf x := by
      ext x; rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, heven x, stdGaussPdf_neg x]
    rw [heq] at h; exact h
  have hsplit : ∫ x in Ioi (0 : ℝ), f x * stdGaussPdf x =
      (∫ x in (0 : ℝ)..(6 : ℝ), f x * stdGaussPdf x) +
      ∫ x in Ioi (6 : ℝ), f x * stdGaussPdf x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
        ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
        Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 6)]
  rw [hsym, hsplit]; ring

theorem b4EvalBin_sound (segs : List B4Seg)
    (hchain : b4CheckSegChain 0 segs = true) (hval : ∀ s ∈ segs, B4SegValid s)
    {sloI shiI : Int} {c : ℝ}
    (hlo : (sloI : ℝ) / (b4GSc : ℝ) ≤ Real.log c / 2 ∨ sloI = -10 * b4GSc)
    (hhi : Real.log c / 2 ≤ (shiI : ℝ) / (b4GSc : ℝ))
    (hok_shi : ∀ s ∈ segs, b4SegOkForShi s shiI = true) :
    let ev := b4EvalBin segs sloI shiI
    let z := b4Clamped c
    let f0 := ∫ x, z x * stdGaussPdf x
    let f2 := ∫ x, z x * hermite2 x * stdGaussPdf x
    let rsq := ∫ x, (z x - f0 - f2 * hermite2 x) ^ 2 * stdGaussPdf x
    (ev.1 : ℝ) / 1000000 ≤ f0 ∧ f0 ≤ (ev.2.1 : ℝ) / 1000000 ∧
    (ev.2.2.1 : ℝ) / 1000000 ≤ f2 ∧ f2 ≤ (ev.2.2.2.1 : ℝ) / 1000000 ∧
    (ev.2.2.2.2 : ℝ) / 1000000 ≤ rsq := by
  intro ev z f0 f2 rsq
  have hG : (0 : ℝ) < (b4GSc : ℝ) := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  have hA := b4LogA_sound
  have hB := b4LogB_sound
  have hTail := b4Tail_valid
  have hcz : Continuous z := b4Clamped_continuous c
  have hbz : ∀ x, |z x| ≤ 1 := b4Clamped_abs_le_one c
  have hez : ∀ x, z (-x) = z x := b4Clamped_even c
  have hh2_ev : ∀ x, hermite2 (-x) = hermite2 x := fun x => by simp [hermite2]
  have hp1 := b4Pass1Aux_sound sloI shiI c hhi segs 0 0 0 0 0 [] hchain hval hok_shi hlo (fun _ h => by cases h)
  dsimp only at hp1
  simp only [Int.cast_zero, zero_div, sub_zero, List.map_nil, List.sum_nil, zero_add] at hp1
  set p1 := b4Pass1Aux sloI shiI 0 0 0 0 [] segs
  set ztl := min (max (b4TailG + sloI) b4LogALo) b4LogBLo
  have hzt_bd : ∀ t ∈ Ioi (6 : ℝ), (ztl : ℝ) / (b4GSc : ℝ) ≤ z t ∧ z t ≤ (b4LogBHi : ℝ) / (b4GSc : ℝ) := by
    intro t ht
    have ht6 : (6 : ℝ) ≤ t := le_of_lt ht
    constructor
    · dsimp only [ztl]
      rw [Int.cast_min, Int.cast_max, ← min_div_div_right hG.le, ← max_div_div_right hG.le]
      rcases hlo with hlo_c | rfl
      · unfold z b4Clamped
        refine le_min ((min_le_right _ _).trans hB.1)
          ((min_le_left _ _).trans (max_le (le_trans ?_ (le_max_right _ _)) (le_trans hA.1 (le_max_left _ _))))
        have hmono := log_invMillsNorm_monotoneOn_Ici (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 6))
          (Set.mem_Ici.mpr (by linarith only [ht6])) ht6
        rw [Int.cast_add, add_div]
        linarith only [hTail.2.2.2.2, hmono, hlo_c]
      · have hleA : b4TailG + (-10 * b4GSc) ≤ b4LogALo := by decide
        have hmax : max (((b4TailG + (-10 * b4GSc) : Int) : ℝ) / (b4GSc : ℝ)) ((b4LogALo : ℝ) / (b4GSc : ℝ)) =
            (b4LogALo : ℝ) / (b4GSc : ℝ) := max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hleA) hG.le)
        rw [hmax]
        exact (min_le_left _ _).trans (hA.1.trans (b4Clamped_ge_logA c t))
    · exact (b4Clamped_le_logB c t).trans hB.2
  have hiz1 : Integrable (fun x => z x * stdGaussPdf x) :=
    integrable_mul_stdGaussPdf_of_bounded hcz hbz
  have hiz2 : Integrable (fun x => z x ^ 2 * stdGaussPdf x) :=
    integrable_mul_stdGaussPdf_of_bounded (hcz.pow 2) (fun x => by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hbz x) 2).trans_eq (one_pow 2))
  have hizh : Integrable (fun x => z x * hermite2 x * stdGaussPdf x) := by
    have hdom : Integrable (fun x : ℝ => (1 + x ^ 2) * stdGaussPdf x) :=
      (integrable_stdGaussPdf.add (integrable_pow_mul_stdGaussPdf 2)).congr
        (Filter.Eventually.of_forall fun x => by change stdGaussPdf x + x ^ 2 * stdGaussPdf x = (1 + x ^ 2) * stdGaussPdf x; ring)
    refine hdom.mono' ((hcz.mul (by unfold hermite2; fun_prop)).mul stdGaussPdf_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
    have hh2 : |hermite2 x| ≤ 1 + x ^ 2 := by
      unfold hermite2; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      have ha : |x ^ 2 - 1| ≤ x ^ 2 + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x), abs_one])
      have hs : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_self (abs_nonneg _) hs).trans (by linarith)
    have hm := mul_le_mul (hbz x) hh2 (abs_nonneg _) zero_le_one
    rw [one_mul] at hm; exact mul_le_mul_of_nonneg_right hm (stdGaussPdf_pos x).le
  have htail_f0L : (b4MulIvLo ztl b4TailPt.1 b4TailPt.2 : ℝ) / (b4GSc : ℝ) ≤
      2 * ∫ t in Ioi (6 : ℝ), z t * stdGaussPdf t := by
    have h1 := b4MulIvLo_sound ztl b4TailPt.1 b4TailPt.2 hTail.1 hTail.2.1
    have h2 : ((ztl : ℝ) / (b4GSc : ℝ)) * (2 * stdNormTail 6) ≤ 2 * ∫ t in Ioi (6 : ℝ), z t * stdGaussPdf t := by
      unfold stdNormTail
      rw [show ((ztl : ℝ) / (b4GSc : ℝ)) * (2 * ∫ x in Ioi (6 : ℝ), stdGaussPdf x) =
          2 * ∫ x in Ioi (6 : ℝ), ((ztl : ℝ) / (b4GSc : ℝ)) * stdGaussPdf x by rw [integral_const_mul]; ring]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrable_stdGaussPdf.const_mul _).integrableOn hiz1.integrableOn measurableSet_Ioi
          fun t ht => mul_le_mul_of_nonneg_right (hzt_bd t ht).1 (stdGaussPdf_pos t).le) (by norm_num)
    exact h1.trans h2
  have htail_f0H : 2 * ∫ t in Ioi (6 : ℝ), z t * stdGaussPdf t ≤
      (b4MulIvHi b4LogBHi b4TailPt.1 b4TailPt.2 : ℝ) / (b4GSc : ℝ) := by
    have h1 := b4MulIvHi_sound b4LogBHi b4TailPt.1 b4TailPt.2 hTail.1 hTail.2.1
    have h2 : 2 * ∫ t in Ioi (6 : ℝ), z t * stdGaussPdf t ≤ ((b4LogBHi : ℝ) / (b4GSc : ℝ)) * (2 * stdNormTail 6) := by
      unfold stdNormTail
      rw [show ((b4LogBHi : ℝ) / (b4GSc : ℝ)) * (2 * ∫ x in Ioi (6 : ℝ), stdGaussPdf x) =
          2 * ∫ x in Ioi (6 : ℝ), ((b4LogBHi : ℝ) / (b4GSc : ℝ)) * stdGaussPdf x by rw [integral_const_mul]; ring]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hiz1.integrableOn (integrable_stdGaussPdf.const_mul _).integrableOn measurableSet_Ioi
          fun t ht => mul_le_mul_of_nonneg_right (hzt_bd t ht).2 (stdGaussPdf_pos t).le) (by norm_num)
    exact h2.trans h1
  have hih_ioi : IntegrableOn (fun t => hermite2 t * stdGaussPdf t) (Ioi (6 : ℝ)) := by
    have hrew : (fun x : ℝ => hermite2 x * stdGaussPdf x) =
        fun x => (Real.sqrt 2)⁻¹ * (x ^ 2 * stdGaussPdf x - stdGaussPdf x) := by
      ext x; unfold hermite2; ring
    rw [hrew]; exact (((integrable_pow_mul_stdGaussPdf 2).sub integrable_stdGaussPdf).const_mul _).integrableOn
  have hh2_6 : ∀ t ∈ Ioi (6 : ℝ), 0 ≤ hermite2 t := fun t ht => by
    unfold hermite2; refine div_nonneg ?_ (Real.sqrt_nonneg _); have : (6 : ℝ) < t := ht; nlinarith only [this]
  have htail_f2L : (b4MulIvLo ztl b4TailWt.1 b4TailWt.2 : ℝ) / (b4GSc : ℝ) ≤
      2 * ∫ t in Ioi (6 : ℝ), z t * hermite2 t * stdGaussPdf t := by
    have h1 := b4MulIvLo_sound ztl b4TailWt.1 b4TailWt.2 hTail.2.2.1 hTail.2.2.2.1
    have h2 : ((ztl : ℝ) / (b4GSc : ℝ)) * (2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t) ≤
        2 * ∫ t in Ioi (6 : ℝ), z t * hermite2 t * stdGaussPdf t := by
      rw [show ((ztl : ℝ) / (b4GSc : ℝ)) * (2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t) =
          2 * ∫ t in Ioi (6 : ℝ), ((ztl : ℝ) / (b4GSc : ℝ)) * (hermite2 t * stdGaussPdf t) by rw [integral_const_mul]; ring]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hih_ioi.const_mul _) hizh.integrableOn measurableSet_Ioi fun t ht => by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hzt_bd t ht).1 (hh2_6 t ht)) (stdGaussPdf_pos t).le
          linarith only [this]) (by norm_num)
    exact h1.trans h2
  have htail_f2H : 2 * ∫ t in Ioi (6 : ℝ), z t * hermite2 t * stdGaussPdf t ≤
      (b4MulIvHi b4LogBHi b4TailWt.1 b4TailWt.2 : ℝ) / (b4GSc : ℝ) := by
    have h1 := b4MulIvHi_sound b4LogBHi b4TailWt.1 b4TailWt.2 hTail.2.2.1 hTail.2.2.2.1
    have h2 : 2 * ∫ t in Ioi (6 : ℝ), z t * hermite2 t * stdGaussPdf t ≤
        ((b4LogBHi : ℝ) / (b4GSc : ℝ)) * (2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t) := by
      rw [show ((b4LogBHi : ℝ) / (b4GSc : ℝ)) * (2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t) =
          2 * ∫ t in Ioi (6 : ℝ), ((b4LogBHi : ℝ) / (b4GSc : ℝ)) * (hermite2 t * stdGaussPdf t) by rw [integral_const_mul]; ring]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hizh.integrableOn (hih_ioi.const_mul _) measurableSet_Ioi fun t ht => by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hzt_bd t ht).2 (hh2_6 t ht)) (stdGaussPdf_pos t).le
          linarith only [this]) (by norm_num)
    exact h2.trans h1
  set f0l := p1.1 + b4MulIvLo ztl b4TailPt.1 b4TailPt.2
  set f0h := p1.2.1 + b4MulIvHi b4LogBHi b4TailPt.1 b4TailPt.2
  set f2l := p1.2.2.1 + b4MulIvLo ztl b4TailWt.1 b4TailWt.2
  set f2h := p1.2.2.2.1 + b4MulIvHi b4LogBHi b4TailWt.1 b4TailWt.2
  have hf0_split := integral_even_split_6 hez hiz1
  have hf2_split : f2 = (2 * ∫ t in (0 : ℝ)..(6 : ℝ), z t * hermite2 t * stdGaussPdf t) +
      (2 * ∫ t in Ioi (6 : ℝ), z t * hermite2 t * stdGaussPdf t) := by
    have h := integral_even_split_6 (f := fun x => z x * hermite2 x) (fun x => by rw [hez x, hh2_ev x]) hizh
    exact h
  have hf0L : (f0l : ℝ) / (b4GSc : ℝ) ≤ f0 := by
    dsimp only [f0, f0l]; rw [hf0_split, Int.cast_add, add_div]; linarith only [hp1.1, htail_f0L]
  have hf0H : f0 ≤ (f0h : ℝ) / (b4GSc : ℝ) := by
    dsimp only [f0, f0h]; rw [hf0_split, Int.cast_add, add_div]; linarith only [hp1.2.1, htail_f0H]
  have hf2L : (f2l : ℝ) / (b4GSc : ℝ) ≤ f2 := by
    dsimp only [f2l]; rw [hf2_split, Int.cast_add, add_div]; linarith only [hp1.2.2.1, htail_f2L]
  have hf2H : f2 ≤ (f2h : ℝ) / (b4GSc : ℝ) := by
    dsimp only [f2h]; rw [hf2_split, Int.cast_add, add_div]; linarith only [hp1.2.2.2.1, htail_f2H]
  set mu := b4Fdiv (f0l + f0h) 2
  set muR : ℝ := (mu : ℝ) / (b4GSc : ℝ)
  set em2 := b4Pass2Aux mu 0 p1.2.2.2.2
  have hem2_seg : (em2 : ℝ) / (b4GSc : ℝ) ≤ 2 * ∫ t in (0 : ℝ)..(6 : ℝ), (z t - muR) ^ 2 * stdGaussPdf t := by
    have h2 := b4Pass2Aux_sound mu c p1.2.2.2.2 0 hp1.2.2.2.2.1
    simp only [Int.cast_zero, sub_zero] at h2
    rw [hp1.2.2.2.2.2 muR] at h2
    exact h2
  have hiz_mu : Integrable (fun x => (z x - muR) ^ 2 * stdGaussPdf x) :=
    integrable_mul_stdGaussPdf_of_bounded ((hcz.sub continuous_const).pow 2) (fun x => by
      rw [abs_pow]
      have h1 : |z x - muR| ≤ 1 + |muR| := (abs_sub _ _).trans (add_le_add (hbz x) le_rfl)
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have htail_em2 : ∀ (d : Int), (∀ t ∈ Ioi (6 : ℝ), ((d : ℝ) / (b4GSc : ℝ)) ^ 2 ≤ (z t - muR) ^ 2) →
      (b4Fdiv (b4TailPt.1 * b4Fdiv (d * d) b4GSc) b4GSc : ℝ) / (b4GSc : ℝ) ≤
        2 * ∫ t in Ioi (6 : ℝ), (z t - muR) ^ 2 * stdGaussPdf t := by
    intro d hd
    have hd2 : (b4Fdiv (d * d) b4GSc : ℝ) / (b4GSc : ℝ) ≤ ((d : ℝ) / (b4GSc : ℝ)) ^ 2 := by
      have h1 := b4Fdiv_le (d * d) b4GSc hGi
      rw [div_pow, div_le_div_iff₀ hG (sq_pos_of_pos hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (b4Fdiv (d * d) b4GSc : ℝ) * (b4GSc : ℝ) ^ 2 = (b4Fdiv (d * d) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      have hR : (d : ℝ) ^ 2 * (b4GSc : ℝ) = (d : ℝ) * (d : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hL, hR]
    have hpt1_nn : (0 : ℝ) ≤ (b4TailPt.1 : ℝ) / (b4GSc : ℝ) := by unfold b4TailPt b4GSc; norm_num
    have hprod : (b4Fdiv (b4TailPt.1 * b4Fdiv (d * d) b4GSc) b4GSc : ℝ) / (b4GSc : ℝ) ≤
        ((b4TailPt.1 : ℝ) / (b4GSc : ℝ)) * ((b4Fdiv (d * d) b4GSc : ℝ) / (b4GSc : ℝ)) := by
      have h1 := b4Fdiv_le (b4TailPt.1 * b4Fdiv (d * d) b4GSc) b4GSc hGi
      rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (b4Fdiv (b4TailPt.1 * b4Fdiv (d * d) b4GSc) b4GSc : ℝ) * ((b4GSc : ℝ) * (b4GSc : ℝ)) =
          (b4Fdiv (b4TailPt.1 * b4Fdiv (d * d) b4GSc) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hL]
    have hstep1 : ((b4TailPt.1 : ℝ) / (b4GSc : ℝ)) * ((b4Fdiv (d * d) b4GSc : ℝ) / (b4GSc : ℝ)) ≤
        (2 * stdNormTail 6) * ((d : ℝ) / (b4GSc : ℝ)) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hd2 hpt1_nn).trans (mul_le_mul_of_nonneg_right hTail.1 (sq_nonneg _))
    have hstep2 : (2 * stdNormTail 6) * ((d : ℝ) / (b4GSc : ℝ)) ^ 2 ≤
        2 * ∫ t in Ioi (6 : ℝ), (z t - muR) ^ 2 * stdGaussPdf t := by
      unfold stdNormTail
      rw [show (2 * ∫ x in Ioi (6 : ℝ), stdGaussPdf x) * ((d : ℝ) / (b4GSc : ℝ)) ^ 2 =
          2 * ∫ x in Ioi (6 : ℝ), ((d : ℝ) / (b4GSc : ℝ)) ^ 2 * stdGaussPdf x by rw [integral_const_mul]; ring]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrable_stdGaussPdf.const_mul _).integrableOn hiz_mu.integrableOn measurableSet_Ioi
          fun t ht => mul_le_mul_of_nonneg_right (hd t ht) (stdGaussPdf_pos t).le) (by norm_num)
    exact hprod.trans (hstep1.trans hstep2)
  set em2' :=
    if ztl ≥ mu then em2 + b4Fdiv (b4TailPt.1 * b4Fdiv ((ztl - mu) * (ztl - mu)) b4GSc) b4GSc
    else if b4LogBHi ≤ mu then em2 + b4Fdiv (b4TailPt.1 * b4Fdiv ((b4LogBHi - mu) * (b4LogBHi - mu)) b4GSc) b4GSc
    else em2
  have hem2'_le : (em2' : ℝ) / (b4GSc : ℝ) ≤ ∫ x : ℝ, (z x - muR) ^ 2 * stdGaussPdf x := by
    have hsplit := integral_even_split_6 (f := fun x => (z x - muR) ^ 2) (fun x => by rw [hez x]) hiz_mu
    rw [hsplit]
    dsimp only [em2']
    split_ifs with h1 h2
    · rw [Int.cast_add, add_div]
      have ht := htail_em2 (ztl - mu) fun t ht => by
        have hnn : 0 ≤ ((ztl - mu : Int) : ℝ) / (b4GSc : ℝ) := by
          rw [Int.cast_sub, sub_div]; exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h1) hG.le)
        have hle : ((ztl - mu : Int) : ℝ) / (b4GSc : ℝ) ≤ z t - muR := by
          rw [Int.cast_sub, sub_div]; linarith only [(hzt_bd t ht).1]
        exact pow_le_pow_left₀ hnn hle 2
      linarith only [hem2_seg, ht]
    · rw [Int.cast_add, add_div]
      have ht := htail_em2 (b4LogBHi - mu) fun t ht => by
        have hnp : ((b4LogBHi - mu : Int) : ℝ) / (b4GSc : ℝ) ≤ 0 := by
          rw [Int.cast_sub, sub_div]; exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h2) hG.le)
        have hge : z t - muR ≤ ((b4LogBHi - mu : Int) : ℝ) / (b4GSc : ℝ) := by
          rw [Int.cast_sub, sub_div]; linarith only [(hzt_bd t ht).2]
        have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hnp) (neg_le_neg hge) 2
        have he1 : (-(((b4LogBHi - mu : Int) : ℝ) / (b4GSc : ℝ))) ^ 2 = (((b4LogBHi - mu : Int) : ℝ) / (b4GSc : ℝ)) ^ 2 := by ring
        have he2 : (-(z t - muR)) ^ 2 = (z t - muR) ^ 2 := by ring
        linarith only [hsq, he1, he2]
      linarith only [hem2_seg, ht]
    · have hnn : 0 ≤ 2 * ∫ t in Ioi (6 : ℝ), (z t - muR) ^ 2 * stdGaussPdf t :=
        mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun t _ =>
          mul_nonneg (sq_nonneg _) (stdGaussPdf_pos t).le)
      linarith only [hem2_seg, hnn]
  set fm := max (if f0l < mu then mu - f0l else f0l - mu) (if f0h < mu then mu - f0h else f0h - mu)
  have hfm_ge : |f0 - muR| ≤ (fm : ℝ) / (b4GSc : ℝ) := by
    have h1 : |((f0l : ℝ) / (b4GSc : ℝ)) - muR| ≤ (fm : ℝ) / (b4GSc : ℝ) := by
      dsimp only [fm, muR]; rw [Int.cast_max, ← max_div_div_right hG.le]
      refine le_trans ?_ (le_max_left _ _)
      split_ifs with hlt
      · have hltR : (f0l : ℝ) / (b4GSc : ℝ) ≤ (mu : ℝ) / (b4GSc : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hG.le
        rw [abs_of_nonpos (sub_nonpos.mpr hltR), Int.cast_sub, sub_div]; linarith
      · push Not at hlt
        have hgeR : (mu : ℝ) / (b4GSc : ℝ) ≤ (f0l : ℝ) / (b4GSc : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hG.le
        rw [abs_of_nonneg (sub_nonneg.mpr hgeR), Int.cast_sub, sub_div]
    have h2 : |((f0h : ℝ) / (b4GSc : ℝ)) - muR| ≤ (fm : ℝ) / (b4GSc : ℝ) := by
      dsimp only [fm, muR]; rw [Int.cast_max, ← max_div_div_right hG.le]
      refine le_trans ?_ (le_max_right _ _)
      split_ifs with hlt
      · have hltR : (f0h : ℝ) / (b4GSc : ℝ) ≤ (mu : ℝ) / (b4GSc : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hG.le
        rw [abs_of_nonpos (sub_nonpos.mpr hltR), Int.cast_sub, sub_div]; linarith
      · push Not at hlt
        have hgeR : (mu : ℝ) / (b4GSc : ℝ) ≤ (f0h : ℝ) / (b4GSc : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hG.le
        rw [abs_of_nonneg (sub_nonneg.mpr hgeR), Int.cast_sub, sub_div]
    rw [abs_le] at h1 h2 ⊢
    exact ⟨by linarith only [h1.1, hf0L], by linarith only [h2.2, hf0H]⟩
  have hfm_sq : (f0 - muR) ^ 2 ≤ (b4Cdiv (fm * fm) b4GSc : ℝ) / (b4GSc : ℝ) := by
    have hsq1 : (f0 - muR) ^ 2 ≤ ((fm : ℝ) / (b4GSc : ℝ)) ^ 2 := by
      rw [← sq_abs (f0 - muR)]; exact pow_le_pow_left₀ (abs_nonneg _) hfm_ge 2
    have hsq2 : ((fm : ℝ) / (b4GSc : ℝ)) ^ 2 ≤ (b4Cdiv (fm * fm) b4GSc : ℝ) / (b4GSc : ℝ) := by
      have h1 := le_b4Cdiv (fm * fm) b4GSc hGi
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hG) hG]
      have h3 := (div_le_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (fm : ℝ) ^ 2 * (b4GSc : ℝ) = (fm : ℝ) * (fm : ℝ) * (b4GSc : ℝ) := by ring
      have hR : (b4Cdiv (fm * fm) b4GSc : ℝ) * (b4GSc : ℝ) ^ 2 = (b4Cdiv (fm * fm) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hL, hR]
    exact hsq1.trans hsq2
  set vlo := max 0 (em2' - b4Cdiv (fm * fm) b4GSc)
  set f22 := max (b4Cdiv (f2l * f2l) b4GSc) (b4Cdiv (f2h * f2h) b4GSc)
  set rlo := max 0 (vlo - f22)
  have hf2_sq : f2 ^ 2 ≤ (f22 : ℝ) / (b4GSc : ℝ) := by
    have hcdiv_sq : ∀ x : Int, ((x : ℝ) / (b4GSc : ℝ)) ^ 2 ≤ (b4Cdiv (x * x) b4GSc : ℝ) / (b4GSc : ℝ) := by
      intro x
      have h1 := le_b4Cdiv (x * x) b4GSc hGi
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hG) hG]
      have h3 := (div_le_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (x : ℝ) ^ 2 * (b4GSc : ℝ) = (x : ℝ) * (x : ℝ) * (b4GSc : ℝ) := by ring
      have hR : (b4Cdiv (x * x) b4GSc : ℝ) * (b4GSc : ℝ) ^ 2 = (b4Cdiv (x * x) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hL, hR]
    dsimp only [f22]; rw [Int.cast_max, ← max_div_div_right hG.le]
    rcases le_or_gt 0 f2 with hf2_nn | hf2_neg
    · exact (pow_le_pow_left₀ hf2_nn hf2H 2).trans ((hcdiv_sq f2h).trans (le_max_right _ _))
    · have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hf2_neg.le) (neg_le_neg hf2L) 2
      rw [neg_sq, neg_sq] at hsq
      exact hsq.trans ((hcdiv_sq f2l).trans (le_max_left _ _))
  have hrsq_id : rsq = (∫ x : ℝ, z x ^ 2 * stdGaussPdf x) - f0 ^ 2 - f2 ^ 2 := by
    have hih : Integrable (fun x : ℝ => hermite2 x * stdGaussPdf x) := by
      have hrew : (fun x : ℝ => hermite2 x * stdGaussPdf x) =
          fun x => (Real.sqrt 2)⁻¹ * (x ^ 2 * stdGaussPdf x - stdGaussPdf x) := by
        ext x; unfold hermite2; ring
      rw [hrew]; exact ((integrable_pow_mul_stdGaussPdf 2).sub integrable_stdGaussPdf).const_mul _
    have hih2 : Integrable (fun x : ℝ => hermite2 x ^ 2 * stdGaussPdf x) := by
      have hrew : (fun x : ℝ => hermite2 x ^ 2 * stdGaussPdf x) =
          fun x => (1 / 2 : ℝ) * (x ^ 4 * stdGaussPdf x - 2 * (x ^ 2 * stdGaussPdf x) + stdGaussPdf x) := by
        ext x; unfold hermite2; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hrew]
      exact (((integrable_pow_mul_stdGaussPdf 4).sub ((integrable_pow_mul_stdGaussPdf 2).const_mul 2)).add integrable_stdGaussPdf).const_mul _
    have hexp : (fun x : ℝ => (z x - f0 - f2 * hermite2 x) ^ 2 * stdGaussPdf x) =
        fun x => (((z x ^ 2 * stdGaussPdf x - (2 * f0) * (z x * stdGaussPdf x)) -
          (2 * f2) * (z x * hermite2 x * stdGaussPdf x)) +
          (f0 ^ 2 * stdGaussPdf x + (2 * f0 * f2) * (hermite2 x * stdGaussPdf x))) +
          f2 ^ 2 * (hermite2 x ^ 2 * stdGaussPdf x) := by ext x; ring
    dsimp only [rsq]
    rw [hexp,
        integral_add (iAdd (iSub (iSub hiz2 (hiz1.const_mul _)) (hizh.const_mul _))
          (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _))) (hih2.const_mul _),
        integral_add (iSub (iSub hiz2 (hiz1.const_mul _)) (hizh.const_mul _))
          (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _)),
        integral_sub (iSub hiz2 (hiz1.const_mul _)) (hizh.const_mul _),
        integral_sub hiz2 (hiz1.const_mul _),
        integral_add (integrable_stdGaussPdf.const_mul _) (hih.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_stdGaussPdf, gauss_expect_hermite2, gauss_expect_hermite2_sq]
    dsimp only [f0, f2]; ring
  have hrsq_nn : 0 ≤ rsq := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
  have hvar_eq := gauss_var_midpoint_shift z muR hiz1 hiz2
  dsimp only at hvar_eq
  have hvlo_le : (vlo : ℝ) / (b4GSc : ℝ) ≤ (∫ x : ℝ, z x ^ 2 * stdGaussPdf x) - f0 ^ 2 := by
    dsimp only [vlo]; rw [Int.cast_max, Int.cast_zero, Int.cast_sub, ← max_div_div_right hG.le, zero_div, sub_div]
    refine max_le ?_ ?_
    · linarith only [hrsq_id, hrsq_nn, sq_nonneg f2]
    · linarith only [hvar_eq, hem2'_le, hfm_sq]
  have hrlo_le : (rlo : ℝ) / (b4GSc : ℝ) ≤ rsq := by
    dsimp only [rlo]; rw [Int.cast_max, Int.cast_zero, Int.cast_sub, ← max_div_div_right hG.le, zero_div, sub_div]
    exact max_le hrsq_nn (by linarith only [hrsq_id, hvlo_le, hf2_sq])
  have hfd1000 : ∀ x : Int, (b4Fdiv x 1000 : ℝ) / 1000000 ≤ (x : ℝ) / (b4GSc : ℝ) := fun x => by
    have h1 := b4Fdiv_le x 1000 (by decide)
    unfold b4GSc; push_cast
    rw [show (x : ℝ) / 1000000000 = ((x : ℝ) / 1000) / 1000000 by ring]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  have hcd1000 : ∀ x : Int, (x : ℝ) / (b4GSc : ℝ) ≤ (b4Cdiv x 1000 : ℝ) / 1000000 := fun x => by
    have h1 := le_b4Cdiv x 1000 (by decide)
    unfold b4GSc; push_cast
    rw [show (x : ℝ) / 1000000000 = ((x : ℝ) / 1000) / 1000000 by ring]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  dsimp only [ev, b4EvalBin]
  refine ⟨(hfd1000 f0l).trans hf0L, hf0H.trans (hcd1000 f0h),
          (hfd1000 f2l).trans hf2L, hf2H.trans (hcd1000 f2h),
          (hfd1000 rlo).trans hrlo_le⟩


@[expose] def b4CheckBinChain (cur hi : Nat) : List (Nat × Nat × Int × Int × Int × Int × Int × Int) → Bool
  | [] => decide (cur == hi)
  | b :: rest => decide (b.1 == cur && b.1 < b.2.1) && b4CheckBinChain b.2.1 hi rest

private theorem b4BinTable_chain_ok : b4CheckBinChain 0 10000 b4BinTable = true := by decide +kernel
private theorem b4GridBinsM_chain_ok : b4CheckBinChain 3300 4100 b4GridBinsM = true := by decide +kernel
private theorem b4GridBinsO_chain_ok : b4CheckBinChain 2890 4780 b4GridBinsO = true := by decide +kernel

private lemma b4CheckBinChain_le {a hi : Nat} {bs : List (Nat × Nat × Int × Int × Int × Int × Int × Int)}
    (hch : b4CheckBinChain a hi bs = true) : a ≤ hi := by
  induction bs generalizing a with
  | nil => simp only [b4CheckBinChain, decide_eq_true_eq, beq_iff_eq] at hch; omega
  | cons b rest ih =>
    simp only [b4CheckBinChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
    have := ih hch.2; omega

private lemma binChain_covers {lo hi : Nat} {bs : List (Nat × Nat × Int × Int × Int × Int × Int × Int)}
    (hlt_lh : lo < hi) (hch : b4CheckBinChain lo hi bs = true) {c : ℝ}
    (hc_lo : (lo : ℝ) / 10000 ≤ c) (hc_hi : c ≤ (hi : ℝ) / 10000) :
    ∃ b ∈ bs, (b.1 : ℝ) / 10000 ≤ c ∧ c ≤ (b.2.1 : ℝ) / 10000 := by
  induction bs generalizing lo with
  | nil =>
    simp only [b4CheckBinChain, decide_eq_true_eq, beq_iff_eq] at hch
    omega
  | cons b rest ih =>
    simp only [b4CheckBinChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch
    obtain ⟨⟨hb1, hlt⟩, hrest⟩ := hch
    by_cases hle : c ≤ (b.2.1 : ℝ) / 10000
    · exact ⟨b, List.mem_cons_self .., by rw [hb1]; exact hc_lo, hle⟩
    · push Not at hle
      cases rest with
      | nil =>
        simp only [b4CheckBinChain, decide_eq_true_eq, beq_iff_eq] at hrest
        rw [hrest] at hle
        linarith only [hle, hc_hi]
      | cons b2 rest2 =>
        have hrest' := hrest
        simp only [b4CheckBinChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest'
        have hle_hi := b4CheckBinChain_le hrest'.2
        have hlt2 : b.2.1 < hi := by omega
        obtain ⟨b', hb'_mem, hb'_lo, hb'_hi⟩ := ih hlt2 hrest hle.le
        exact ⟨b', List.mem_cons_of_mem _ hb'_mem, hb'_lo, hb'_hi⟩

private lemma b4GridKIntLB_sound {a b : Nat × Nat × Int × Int × Int × Int × Int × Int}
    {f01 f21 r1sq f02 f22 r2sq : ℝ}
    (hf01L : (a.2.2.1 : ℝ) / 1000000 ≤ f01) (hf01H : f01 ≤ (a.2.2.2.1 : ℝ) / 1000000)
    (hf21L : (a.2.2.2.2.1 : ℝ) / 1000000 ≤ f21) (hf21H : f21 ≤ (a.2.2.2.2.2.1 : ℝ) / 1000000)
    (_hs1_nn : 0 ≤ (a.2.2.2.2.2.2.2 : ℝ) / 1000000) (hs1 : (a.2.2.2.2.2.2.2 : ℝ) / 1000000 ≤ Real.sqrt r1sq)
    (hf02L : (b.2.2.1 : ℝ) / 1000000 ≤ f02) (hf02H : f02 ≤ (b.2.2.2.1 : ℝ) / 1000000)
    (hf22L : (b.2.2.2.2.1 : ℝ) / 1000000 ≤ f22) (hf22H : f22 ≤ (b.2.2.2.2.2.1 : ℝ) / 1000000)
    (hs2_nn : 0 ≤ (b.2.2.2.2.2.2.2 : ℝ) / 1000000) (hs2 : (b.2.2.2.2.2.2.2 : ℝ) / 1000000 ≤ Real.sqrt r2sq)
    (hr1 : 0 ≤ r1sq) (_hr2 : 0 ≤ r2sq) (hf2_prod_nn : 0 ≤ f21 * f22) :
    let K_base := ((f01 - f02) ^ 2 + (f21 - f22) ^ 2 + (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2) +
      2 * (f21 * f22) * (1 / 4) + 2 * Real.sqrt (r1sq * r2sq) * (7 / 16)
    (b4GridKIntLB a b : ℝ) / (16 * (1000000000000000000 : ℝ)) ≤ c2pt (Real.log (10 / 3)) * K_base := by
  intro K_base
  set f01l := a.2.2.1; set f01h := a.2.2.2.1; set f21l := a.2.2.2.2.1; set f21h := a.2.2.2.2.2.1; set s1 := a.2.2.2.2.2.2.2
  set f02l := b.2.2.1; set f02h := b.2.2.2.1; set f22l := b.2.2.2.2.1; set f22h := b.2.2.2.2.2.1; set s2 := b.2.2.2.2.2.2.2
  set d0 := max 0 (max (f01l - f02h) (f02l - f01h))
  set d2 := max 0 (max (f21l - f22h) (f22l - f21h))
  set prod2 := min (min (f21l * f22l) (f21l * f22h)) (min (f21h * f22l) (f21h * f22h))
  have hd0_sq : ((d0 : ℝ) / 1000000) ^ 2 ≤ (f01 - f02) ^ 2 := by
    have hnn : 0 ≤ (d0 : ℝ) / 1000000 := div_nonneg (by exact_mod_cast le_max_left 0 _) (by norm_num)
    have hle : (d0 : ℝ) / 1000000 ≤ |f01 - f02| := by
      dsimp only [d0]; rw [Int.cast_max, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_sub,
        ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 1000000), ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 1000000),
        zero_div, sub_div, sub_div]
      refine max_le (abs_nonneg _) (max_le ?_ ?_)
      · exact (show (f01l : ℝ) / 1000000 - (f02h : ℝ) / 1000000 ≤ f01 - f02 by linarith only [hf01L, hf02H]).trans (le_abs_self _)
      · exact (show (f02l : ℝ) / 1000000 - (f01h : ℝ) / 1000000 ≤ -(f01 - f02) by linarith only [hf02L, hf01H]).trans (neg_le_abs _)
    rw [← sq_abs (f01 - f02)]; exact pow_le_pow_left₀ hnn hle 2
  have hd2_sq : ((d2 : ℝ) / 1000000) ^ 2 ≤ (f21 - f22) ^ 2 := by
    have hnn : 0 ≤ (d2 : ℝ) / 1000000 := div_nonneg (by exact_mod_cast le_max_left 0 _) (by norm_num)
    have hle : (d2 : ℝ) / 1000000 ≤ |f21 - f22| := by
      dsimp only [d2]; rw [Int.cast_max, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_sub,
        ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 1000000), ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 1000000),
        zero_div, sub_div, sub_div]
      refine max_le (abs_nonneg _) (max_le ?_ ?_)
      · exact (show (f21l : ℝ) / 1000000 - (f22h : ℝ) / 1000000 ≤ f21 - f22 by linarith only [hf21L, hf22H]).trans (le_abs_self _)
      · exact (show (f22l : ℝ) / 1000000 - (f21h : ℝ) / 1000000 ≤ -(f21 - f22) by linarith only [hf22L, hf21H]).trans (neg_le_abs _)
    rw [← sq_abs (f21 - f22)]; exact pow_le_pow_left₀ hnn hle 2
  have hprod2 : (prod2 : ℝ) / (1000000000000 : ℝ) ≤ f21 * f22 := by
    have hM : (0 : ℝ) ≤ 1000000000000 := by norm_num
    have hdiv : ∀ p q : Int, ((p : ℝ) / 1000000) * ((q : ℝ) / 1000000) = ((p * q : Int) : ℝ) / 1000000000000 :=
      fun p q => by push_cast; ring
    have hlo : min (min (((f21l : ℝ) / 1000000) * ((f22l : ℝ) / 1000000)) (((f21l : ℝ) / 1000000) * ((f22h : ℝ) / 1000000)))
        (min (((f21h : ℝ) / 1000000) * ((f22l : ℝ) / 1000000)) (((f21h : ℝ) / 1000000) * ((f22h : ℝ) / 1000000))) ≤ f21 * f22 := by
      have hx : min (((f21l : ℝ) / 1000000) * f22) (((f21h : ℝ) / 1000000) * f22) ≤ f21 * f22 := by
        rcases le_or_gt 0 f22 with h | h
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hf21L h)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hf21H h.le)
      have hy : ∀ x : ℝ, min (x * ((f22l : ℝ) / 1000000)) (x * ((f22h : ℝ) / 1000000)) ≤ x * f22 := fun x => by
        rcases le_or_gt 0 x with h | h
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hf22L h)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hf22H h.le)
      exact (min_le_min (hy _) (hy _)).trans hx
    dsimp only [prod2]
    rw [Int.cast_min, Int.cast_min, Int.cast_min, ← min_div_div_right hM, ← min_div_div_right hM, ← min_div_div_right hM]
    simpa only [hdiv] using hlo
  have hs12 : ((s1 : ℝ) / 1000000) * ((s2 : ℝ) / 1000000) ≤ Real.sqrt (r1sq * r2sq) := by
    rw [Real.sqrt_mul hr1]; exact mul_le_mul hs1 hs2 hs2_nn (Real.sqrt_nonneg _)
  have hinner : ((16 * ((d0 : ℝ) * (d0 : ℝ) + (d2 : ℝ) * (d2 : ℝ)) + 8 * (prod2 : ℝ) + 14 * (s1 : ℝ) * (s2 : ℝ)) /
      (16 * (1000000000000 : ℝ))) ≤ K_base := by
    have hrew : (16 * ((d0 : ℝ) * (d0 : ℝ) + (d2 : ℝ) * (d2 : ℝ)) + 8 * (prod2 : ℝ) + 14 * (s1 : ℝ) * (s2 : ℝ)) /
        (16 * (1000000000000 : ℝ)) =
        ((d0 : ℝ) / 1000000) ^ 2 + ((d2 : ℝ) / 1000000) ^ 2 +
        (1 / 2) * ((prod2 : ℝ) / 1000000000000) +
        (7 / 8) * (((s1 : ℝ) / 1000000) * ((s2 : ℝ) / 1000000)) := by ring
    rw [hrew]
    dsimp only [K_base]
    have hsq_nn : 0 ≤ (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2 := sq_nonneg _
    linarith only [hd0_sq, hd2_sq, hprod2, hs12, hsq_nn]
  have hK_nn : 0 ≤ K_base := by
    dsimp only [K_base]
    have h1 : 0 ≤ (f01 - f02) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (f21 - f22) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ Real.sqrt (r1sq * r2sq) := Real.sqrt_nonneg _
    linarith only [h1, h2, h3, h4, hf2_prod_nn]
  have hc2 := c2pt_log_ten_thirds_ge
  have hlhs : (b4GridKIntLB a b : ℝ) / (16 * (1000000000000000000 : ℝ)) =
      ((347670 : ℝ) / 1000000) *
      ((16 * ((d0 : ℝ) * (d0 : ℝ) + (d2 : ℝ) * (d2 : ℝ)) + 8 * (prod2 : ℝ) + 14 * (s1 : ℝ) * (s2 : ℝ)) /
        (16 * (1000000000000 : ℝ))) := by
    unfold b4GridKIntLB; dsimp only [f01l, f01h, f21l, f21h, s1, f02l, f02h, f22l, f22h, s2, d0, d2, prod2]
    push_cast; ring
  rw [hlhs]
  exact (mul_le_mul_of_nonneg_left hinner (by norm_num)).trans (mul_le_mul_of_nonneg_right hc2 hK_nn)

private lemma integrable_mehler_inner {v : ℝ → ℝ} {c x ρ Cv : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hCv : 0 ≤ Cv) (hvc : Continuous v)
    (hvb : ∀ y, |v y| ≤ Cv * (1 + y ^ 2)) :
    Integrable (fun y : ℝ => c * v (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) := by
  set s := Real.sqrt (1 - ρ ^ 2)
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hmaj : Integrable (fun y : ℝ => (|c| * (2 * Cv * (1 + x ^ 2))) * ((1 + y ^ 2) * stdGaussPdf y)) :=
    ((integrable_stdGaussPdf.add (integrable_pow_mul_stdGaussPdf 2)).congr
      (Filter.Eventually.of_forall fun y => by change stdGaussPdf y + y ^ 2 * stdGaussPdf y = (1 + y ^ 2) * stdGaussPdf y; ring)).const_mul _
  refine hmaj.mono' ((continuous_const.mul (hvc.comp (by fun_prop))).mul stdGaussPdf_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos y)]
  have hsq : (ρ * x + s * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    have : (s * x - ρ * y) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hs2, sq_nonneg x, sq_nonneg y]
  have h12 : 1 + (ρ * x + s * y) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith [hsq, sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have hv_le : |v (ρ * x + s * y)| ≤ 2 * Cv * (1 + x ^ 2) * (1 + y ^ 2) :=
    (hvb _).trans ((mul_le_mul_of_nonneg_left h12 hCv).trans_eq (by ring))
  have h1 := mul_le_mul_of_nonneg_left hv_le (abs_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right h1 (stdGaussPdf_pos y).le
  exact h2.trans_eq (by ring)

private lemma integrable_mehler_pair {u v : ℝ → ℝ} {ρ Cu Cv : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (huc : Continuous u) (hub : ∀ x, |u x| ≤ Cu * (1 + x ^ 2))
    (hvc : Continuous v) (hvb : ∀ y, |v y| ≤ Cv * (1 + y ^ 2)) :
    Integrable (fun x : ℝ => (∫ y : ℝ, u x * v (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) * stdGaussPdf y) * stdGaussPdf x) := by
  set s := Real.sqrt (1 - ρ ^ 2)
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hmaj : Integrable (fun p : ℝ × ℝ =>
      (2 * Cu * Cv * ((1 + p.1 ^ 2) ^ 2 * stdGaussPdf p.1)) * ((1 + p.2 ^ 2) * stdGaussPdf p.2))
      (volume.prod volume) := by
    refine Integrable.mul_prod
      (f := fun x : ℝ => 2 * Cu * Cv * ((1 + x ^ 2) ^ 2 * stdGaussPdf x))
      (g := fun y : ℝ => (1 + y ^ 2) * stdGaussPdf y) (μ := volume) (ν := volume) ?_ ?_
    · exact (((integrable_stdGaussPdf.add ((integrable_pow_mul_stdGaussPdf 2).const_mul 2)).add
        (integrable_pow_mul_stdGaussPdf 4)).const_mul (2 * Cu * Cv)).congr
        (Filter.Eventually.of_forall fun x => by
          change (2 * Cu * Cv) * ((stdGaussPdf x + 2 * (x ^ 2 * stdGaussPdf x)) + x ^ 4 * stdGaussPdf x) = _
          ring)
    · exact (integrable_stdGaussPdf.add (integrable_pow_mul_stdGaussPdf 2)).congr
        (Filter.Eventually.of_forall fun y => by change stdGaussPdf y + y ^ 2 * stdGaussPdf y = _; ring)
  have hprod : Integrable (fun p : ℝ × ℝ => u p.1 * v (ρ * p.1 + s * p.2) * (stdGaussPdf p.1 * stdGaussPdf p.2))
      (volume.prod volume) := by
    refine hmaj.mono' (((huc.comp continuous_fst).mul (hvc.comp (by fun_prop))).mul
        ((stdGaussPdf_continuous.comp continuous_fst).mul (stdGaussPdf_continuous.comp continuous_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (mul_pos (stdGaussPdf_pos p.1) (stdGaussPdf_pos p.2))]
    have hsq : (ρ * p.1 + s * p.2) ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
      have : (s * p.1 - ρ * p.2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [hs2, sq_nonneg p.1, sq_nonneg p.2]
    have h12 : 1 + (ρ * p.1 + s * p.2) ^ 2 ≤ 2 * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by
      nlinarith [hsq, sq_nonneg p.1, sq_nonneg p.2, mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]
    have hv_le : |v (ρ * p.1 + s * p.2)| ≤ 2 * Cv * (1 + p.1 ^ 2) * (1 + p.2 ^ 2) :=
      (hvb _).trans ((mul_le_mul_of_nonneg_left h12 hCv).trans_eq (by ring))
    have h1 := mul_le_mul (hub p.1) hv_le (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (mul_pos (stdGaussPdf_pos p.1) (stdGaussPdf_pos p.2)).le).trans_eq (by ring)
  refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

private lemma mehler_2d_diff_sq_identity {z₁ z₂ : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1)
    (hc1 : Continuous z₁) (hb1 : ∀ x, |z₁ x| ≤ 1) (_he1 : ∀ x, z₁ (-x) = z₁ x)
    (hc2 : Continuous z₂) (hb2 : ∀ x, |z₂ x| ≤ 1) (he2 : ∀ x, z₂ (-x) = z₂ x) :
    let s := Real.sqrt (1 - ρ ^ 2)
    let f01 := ∫ x, z₁ x * stdGaussPdf x
    let f21 := ∫ x, z₁ x * hermite2 x * stdGaussPdf x
    let f02 := ∫ x, z₂ x * stdGaussPdf x
    let f22 := ∫ x, z₂ x * hermite2 x * stdGaussPdf x
    let r₁ := fun x => z₁ x - f01 - f21 * hermite2 x
    let r₂ := fun x => z₂ x - f02 - f22 * hermite2 x
    let r1sq := ∫ x, r₁ x ^ 2 * stdGaussPdf x
    let r2sq := ∫ x, r₂ x ^ 2 * stdGaussPdf x
    let covR := ∫ x, (∫ y, r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x
    ∫ x, (∫ y, (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x =
      (f01 - f02) ^ 2 + (f21 ^ 2 + f22 ^ 2 - 2 * f21 * f22 * ρ ^ 2) + (r1sq + r2sq - 2 * covR) := by
  intro s f01 f21 f02 f22 r₁ r₂ r1sq r2sq covR
  have hh2_cont : Continuous hermite2 := by unfold hermite2; fun_prop
  have hh2_ev : ∀ x, hermite2 (-x) = hermite2 x := fun x => by simp [hermite2]
  have hh2_bd : ∀ x, |hermite2 x| ≤ 1 + x ^ 2 := fun x => by
    unfold hermite2; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have ha : |x ^ 2 - 1| ≤ x ^ 2 + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x), abs_one])
    have hs : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_self (abs_nonneg _) hs).trans (by linarith)
  have hiz1 : Integrable (fun x => z₁ x * stdGaussPdf x) := integrable_mul_stdGaussPdf_of_bounded hc1 hb1
  have hiz2 : Integrable (fun x => z₂ x * stdGaussPdf x) := integrable_mul_stdGaussPdf_of_bounded hc2 hb2
  have hiz1sq : Integrable (fun x => z₁ x ^ 2 * stdGaussPdf x) :=
    integrable_mul_stdGaussPdf_of_bounded (hc1.pow 2) (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hb1 x) 2).trans_eq (one_pow 2))
  have hiz2sq : Integrable (fun x => z₂ x ^ 2 * stdGaussPdf x) :=
    integrable_mul_stdGaussPdf_of_bounded (hc2.pow 2) (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hb2 x) 2).trans_eq (one_pow 2))
  have hih : Integrable (fun x => hermite2 x * stdGaussPdf x) := by
    have hrew : (fun x : ℝ => hermite2 x * stdGaussPdf x) =
        fun x => (Real.sqrt 2)⁻¹ * (x ^ 2 * stdGaussPdf x - stdGaussPdf x) := by ext x; unfold hermite2; ring
    rw [hrew]; exact ((integrable_pow_mul_stdGaussPdf 2).sub integrable_stdGaussPdf).const_mul _
  have hih2 : Integrable (fun x => hermite2 x ^ 2 * stdGaussPdf x) := by
    have hrew : (fun x : ℝ => hermite2 x ^ 2 * stdGaussPdf x) =
        fun x => (1 / 2 : ℝ) * (x ^ 4 * stdGaussPdf x - 2 * (x ^ 2 * stdGaussPdf x) + stdGaussPdf x) := by
      ext x; unfold hermite2; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hrew]; exact (((integrable_pow_mul_stdGaussPdf 4).sub ((integrable_pow_mul_stdGaussPdf 2).const_mul 2)).add integrable_stdGaussPdf).const_mul _
  have hdom_q : ∀ {z : ℝ → ℝ}, Continuous z → (∀ x, |z x| ≤ 1) →
      Integrable (fun x => z x * hermite2 x * stdGaussPdf x) := fun hcz hbz => by
    have hdom : Integrable (fun x : ℝ => (1 + x ^ 2) * stdGaussPdf x) :=
      (integrable_stdGaussPdf.add (integrable_pow_mul_stdGaussPdf 2)).congr
        (Filter.Eventually.of_forall fun x => by change stdGaussPdf x + x ^ 2 * stdGaussPdf x = (1 + x ^ 2) * stdGaussPdf x; ring)
    refine hdom.mono' ((hcz.mul hh2_cont).mul stdGaussPdf_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPdf_pos x)]
    have hm := mul_le_mul (hbz x) (hh2_bd x) (abs_nonneg _) zero_le_one
    rw [one_mul] at hm; exact mul_le_mul_of_nonneg_right hm (stdGaussPdf_pos x).le
  have hiz1h := hdom_q hc1 hb1
  have hiz2h := hdom_q hc2 hb2
  have horth : ∀ {z : ℝ → ℝ} (hcz : Continuous z) (hbz : ∀ x, |z x| ≤ 1),
      let a0 := ∫ x, z x * stdGaussPdf x
      let a2 := ∫ x, z x * hermite2 x * stdGaussPdf x
      let r := fun x => z x - a0 - a2 * hermite2 x
      (∫ x, r x * stdGaussPdf x = 0) ∧
      (∫ x, r x * hermite2 x * stdGaussPdf x = 0) ∧
      (∫ x, z x ^ 2 * stdGaussPdf x = a0 ^ 2 + a2 ^ 2 + ∫ x, r x ^ 2 * stdGaussPdf x) := by
    intro z hcz hbz a0 a2 r
    have hiz := integrable_mul_stdGaussPdf_of_bounded hcz hbz
    have hizh := hdom_q hcz hbz
    have hizsq : Integrable (fun x => z x ^ 2 * stdGaussPdf x) :=
      integrable_mul_stdGaussPdf_of_bounded (hcz.pow 2)
        (fun x => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hbz x) 2).trans_eq (one_pow 2))
    refine ⟨?_, ?_, ?_⟩
    · have hf : (fun x => r x * stdGaussPdf x) =
          fun x => (z x * stdGaussPdf x - a0 * stdGaussPdf x) - a2 * (hermite2 x * stdGaussPdf x) := by
        ext x; dsimp only [r]; ring
      rw [hf, integral_sub (iSub hiz (integrable_stdGaussPdf.const_mul a0)) (hih.const_mul a2),
          integral_sub hiz (integrable_stdGaussPdf.const_mul a0),
          integral_const_mul, integral_const_mul, integral_stdGaussPdf, gauss_expect_hermite2]
      dsimp only [a0]; ring
    · have hf : (fun x => r x * hermite2 x * stdGaussPdf x) =
          fun x => (z x * hermite2 x * stdGaussPdf x - a0 * (hermite2 x * stdGaussPdf x)) -
            a2 * (hermite2 x ^ 2 * stdGaussPdf x) := by
        ext x; dsimp only [r]; ring
      rw [hf, integral_sub (iSub hizh (hih.const_mul a0)) (hih2.const_mul a2),
          integral_sub hizh (hih.const_mul a0),
          integral_const_mul, integral_const_mul, gauss_expect_hermite2, gauss_expect_hermite2_sq]
      dsimp only [a2]; ring
    · have hf : (fun x => r x ^ 2 * stdGaussPdf x) =
          fun x => (((z x ^ 2 * stdGaussPdf x - (2 * a0) * (z x * stdGaussPdf x)) -
            (2 * a2) * (z x * hermite2 x * stdGaussPdf x)) +
            (a0 ^ 2 * stdGaussPdf x + (2 * a0 * a2) * (hermite2 x * stdGaussPdf x))) +
            a2 ^ 2 * (hermite2 x ^ 2 * stdGaussPdf x) := by ext x; dsimp only [r]; ring
      rw [hf,
          integral_add (iAdd (iSub (iSub hizsq (hiz.const_mul _)) (hizh.const_mul _))
            (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _))) (hih2.const_mul _),
          integral_add (iSub (iSub hizsq (hiz.const_mul _)) (hizh.const_mul _))
            (iAdd (integrable_stdGaussPdf.const_mul _) (hih.const_mul _)),
          integral_sub (iSub hizsq (hiz.const_mul _)) (hizh.const_mul _),
          integral_sub hizsq (hiz.const_mul _),
          integral_add (integrable_stdGaussPdf.const_mul _) (hih.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_stdGaussPdf, gauss_expect_hermite2, gauss_expect_hermite2_sq]
      dsimp only [a0, a2]; ring
  have ho1 := horth hc1 hb1
  have ho2 := horth hc2 hb2
  have hm_z2 : ∫ x, (∫ y, z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x = f02 :=
    integral_2d_gauss_marginal_snd (M := 1) hρ hc2 (fun y => by have := hb2 y; nlinarith [sq_nonneg y]) zero_le_one he2
  have hm_z2sq : ∫ x, (∫ y, z₂ (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x = ∫ y, z₂ y ^ 2 * stdGaussPdf y :=
    integral_2d_gauss_marginal_snd (f := fun y => z₂ y ^ 2) (M := 1) hρ (hc2.pow 2)
      (fun y => by rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) (hb2 y) 2; nlinarith [sq_nonneg y])
      zero_le_one (fun y => by rw [he2 y])
  have hinner_exp : ∀ x : ℝ,
      (∫ y, (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x =
        z₁ x ^ 2 * stdGaussPdf x -
        2 * ((∫ y, z₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) +
        (∫ y, z₂ (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x := by
    intro x
    have hiA : Integrable (fun y => z₁ x ^ 2 * stdGaussPdf y) := integrable_stdGaussPdf.const_mul _
    have hiB : Integrable (fun y => (2 * z₁ x) * (z₂ (ρ * x + s * y) * stdGaussPdf y)) :=
      (integrable_mul_stdGaussPdf_of_bounded (hc2.comp (by fun_prop)) (fun y => hb2 _)).const_mul _
    have hiC : Integrable (fun y => z₂ (ρ * x + s * y) ^ 2 * stdGaussPdf y) :=
      integrable_mul_stdGaussPdf_of_bounded ((hc2.comp (by fun_prop)).pow 2)
        (fun y => by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hb2 _) 2).trans_eq (one_pow 2))
    have hf : (fun y => (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) =
        fun y => (z₁ x ^ 2 * stdGaussPdf y - (2 * z₁ x) * (z₂ (ρ * x + s * y) * stdGaussPdf y)) +
          z₂ (ρ * x + s * y) ^ 2 * stdGaussPdf y := by ext y; ring
    have hpull : ∫ y, z₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y =
        z₁ x * ∫ y, z₂ (ρ * x + s * y) * stdGaussPdf y := by
      have : (fun y => z₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) =
          fun y => z₁ x * (z₂ (ρ * x + s * y) * stdGaussPdf y) := by ext y; ring
      rw [this, integral_const_mul]
    rw [hf, integral_add (iSub hiA hiB) hiC, integral_sub hiA hiB, integral_const_mul, integral_const_mul,
        integral_stdGaussPdf, hpull]; ring
  have hcr1 : Continuous r₁ := (hc1.sub continuous_const).sub (continuous_const.mul hh2_cont)
  have hcr2 : Continuous r₂ := (hc2.sub continuous_const).sub (continuous_const.mul hh2_cont)
  have hbr1 : ∀ x, |r₁ x| ≤ (1 + |f01| + |f21|) * (1 + x ^ 2) := fun x => by
    dsimp only [r₁]
    have h1 := (abs_sub (z₁ x - f01) (f21 * hermite2 x)).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hh2_bd x) (abs_nonneg f21)
    nlinarith [hb1 x, sq_nonneg x, abs_nonneg f01, abs_nonneg f21]
  have hbr2 : ∀ x, |r₂ x| ≤ (1 + |f02| + |f22|) * (1 + x ^ 2) := fun x => by
    dsimp only [r₂]
    have h1 := (abs_sub (z₂ x - f02) (f22 * hermite2 x)).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hh2_bd x) (abs_nonneg f22)
    nlinarith [hb2 x, sq_nonneg x, abs_nonneg f02, abs_nonneg f22]
  have hpair_z1_z2 := integrable_mehler_pair hρ (Cu := 1) (Cv := 1) zero_le_one zero_le_one
    hc1 (fun x => by have := hb1 x; nlinarith [sq_nonneg x])
    hc2 (fun x => by have := hb2 x; nlinarith [sq_nonneg x])
  have hpair_z2sq := integrable_mehler_pair hρ (u := fun _ => (1 : ℝ)) (v := fun y => z₂ y ^ 2)
    (Cu := 1) (Cv := 1) zero_le_one zero_le_one
    continuous_const (fun x => by norm_num; nlinarith [sq_nonneg x])
    (hc2.pow 2) (fun x => by rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) (hb2 x) 2; nlinarith [sq_nonneg x])
  have hpair_z2sq' : Integrable (fun x => (∫ y, z₂ (ρ * x + s * y) ^ 2 * stdGaussPdf y) * stdGaussPdf x) :=
    hpair_z2sq.congr (Filter.Eventually.of_forall fun x => by
      dsimp only; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring))
  have hcross : ∫ x, (∫ y, z₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
      f01 * f02 + f21 * f22 * ρ ^ 2 + covR := by
    have hswap : ∀ {u v : ℝ → ℝ} {Cu Cv : ℝ}, 0 ≤ Cu → 0 ≤ Cv →
        Continuous u → (∀ x, |u x| ≤ Cu * (1 + x ^ 2)) → (∀ x, u (-x) = u x) →
        Continuous v → (∀ x, |v x| ≤ Cv * (1 + x ^ 2)) → (∀ x, v (-x) = v x) →
        ∫ x, (∫ y, u x * v (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
        ∫ x, (∫ y, v x * u (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x := by
      intro u v Cu Cv hCu hCv huc hub heu hvc hvb hev
      have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
      by_cases hs0 : s = 0
      · have hrho2 : ρ ^ 2 = 1 := by nlinarith [hs2, hs0]
        have hrho : ρ = 1 ∨ ρ = -1 := sq_eq_one_iff.mp hrho2
        have hsame : ∀ {f : ℝ → ℝ}, (∀ x, f (-x) = f x) → ∀ x, f (ρ * x) = f x := fun hf x => by
          rcases hrho with rfl | rfl
          · rw [one_mul]
          · rw [neg_one_mul, hf x]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hs0, zero_mul, add_zero, hsame hev x, hsame heu x]
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        let K : ℝ → ℝ → ℝ := fun x w => stdGaussPdf ((w - ρ * x) / s) * stdGaussPdf x / s
        have hK_eq : ∀ x w : ℝ, K x w =
            ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / s) *
            Real.exp (-(((w - ρ * x) ^ 2 + s ^ 2 * x ^ 2) / (2 * s ^ 2))) := fun x w => by
          dsimp only [K]; unfold stdGaussPdf
          have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((w - ρ * x) / s) ^ 2 / 2)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) / s =
              ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / s) *
              (Real.exp (-(((w - ρ * x) / s) ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2))) := by ring
          rw [h1, ← Real.exp_add]
          congr 2; field_simp [hs_pos.ne']; ring
        have hK_symm : ∀ x w : ℝ, K x w = K w x := fun x w => by
          rw [hK_eq x w, hK_eq w x]; congr 2; congr 1; congr 1
          have : (w - ρ * x) ^ 2 + s ^ 2 * x ^ 2 = (x - ρ * w) ^ 2 + s ^ 2 * w ^ 2 := by
            rw [hs2]; ring
          rw [this]
        have hK_nn : ∀ x w : ℝ, 0 ≤ K x w := fun x w =>
          div_nonneg (mul_nonneg (stdGaussPdf_pos _).le (stdGaussPdf_pos _).le) hs_pos.le
        have hK_le : ∀ x w : ℝ, K x w ≤
            s⁻¹ * (stdGaussPdf (x / Real.sqrt 2) * stdGaussPdf (w / Real.sqrt 2)) := fun x w => by
          rw [hK_eq x w]; unfold stdGaussPdf
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          have hR : s⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x / Real.sqrt 2) ^ 2 / 2)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((w / Real.sqrt 2) ^ 2 / 2)))) =
              ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / s) *
              Real.exp (-((x ^ 2 + w ^ 2) / 4)) := by
            have ha : s⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x / Real.sqrt 2) ^ 2 / 2)) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((w / Real.sqrt 2) ^ 2 / 2)))) =
                ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / s) *
                (Real.exp (-((x / Real.sqrt 2) ^ 2 / 2)) * Real.exp (-((w / Real.sqrt 2) ^ 2 / 2))) := by ring
            rw [ha, ← Real.exp_add]; congr 2
            rw [div_pow, div_pow, h2]; ring
          rw [hR]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hnum : s ^ 2 * (x ^ 2 + w ^ 2) ≤ 2 * ((w - ρ * x) ^ 2 + s ^ 2 * x ^ 2) := by
            have hid : 2 * ((w - ρ * x) ^ 2 + s ^ 2 * x ^ 2) - s ^ 2 * (x ^ 2 + w ^ 2) =
                (x - ρ * w) ^ 2 + (w - ρ * x) ^ 2 := by rw [hs2]; ring
            nlinarith [sq_nonneg (x - ρ * w), sq_nonneg (w - ρ * x)]
          have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
          rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < 2 * s ^ 2)]
          linarith
        have h1d_int : Integrable (fun x : ℝ => (1 + x ^ 2) * stdGaussPdf (x / Real.sqrt 2)) := by
          have hbase : Integrable (fun y : ℝ => (1 + 2 * y ^ 2) * stdGaussPdf y) :=
            (integrable_stdGaussPdf.add ((integrable_pow_mul_stdGaussPdf 2).const_mul 2)).congr
              (Filter.Eventually.of_forall fun y => by
                change stdGaussPdf y + 2 * (y ^ 2 * stdGaussPdf y) = _; ring)
          have hcomp := hbase.comp_mul_left' (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
          refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          have hdiv : (Real.sqrt 2)⁻¹ * x = x / Real.sqrt 2 := by ring
          have hsq : 1 + 2 * ((Real.sqrt 2)⁻¹ * x) ^ 2 = 1 + x ^ 2 := by
            rw [mul_pow, inv_pow, h2]; ring
          dsimp only; rw [hsq, hdiv]
        have hint_K : Integrable (Function.uncurry fun x w => u x * v w * K x w) (volume.prod volume) := by
          have hmaj : Integrable (fun p : ℝ × ℝ =>
              ((Cu * Cv * s⁻¹) * ((1 + p.1 ^ 2) * stdGaussPdf (p.1 / Real.sqrt 2))) *
              ((1 + p.2 ^ 2) * stdGaussPdf (p.2 / Real.sqrt 2))) (volume.prod volume) :=
            Integrable.mul_prod
              (f := fun x : ℝ => (Cu * Cv * s⁻¹) * ((1 + x ^ 2) * stdGaussPdf (x / Real.sqrt 2)))
              (g := fun w : ℝ => (1 + w ^ 2) * stdGaussPdf (w / Real.sqrt 2))
              (μ := volume) (ν := volume) (h1d_int.const_mul _) h1d_int
          have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) :=
            ((stdGaussPdf_continuous.comp ((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const s)).mul
              (stdGaussPdf_continuous.comp continuous_fst)).div_const s
          refine hmaj.mono' (((huc.comp continuous_fst).mul (hvc.comp continuous_snd)).mul hK_cont).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => ?_)
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn p.1 p.2)]
          have h1 := mul_le_mul (hub p.1) (hvb p.2) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 (hK_le p.1 p.2) (hK_nn p.1 p.2) (by positivity)
          exact h2.trans_eq (by ring)
        have hinner_cov : ∀ (f : ℝ → ℝ) (x : ℝ),
            (∫ y : ℝ, f (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
            ∫ w : ℝ, f w * K x w := fun f x => by
          have hmul := MeasureTheory.Measure.integral_comp_mul_left
            (g := fun z : ℝ => f (ρ * x + z) * stdGaussPdf (z / s)) s
          have h1 : (∫ y : ℝ, f (ρ * x + s * y) * stdGaussPdf y) =
              s⁻¹ * ∫ z : ℝ, f (ρ * x + z) * stdGaussPdf (z / s) := by
            have heq : (fun y : ℝ => f (ρ * x + s * y) * stdGaussPdf y) =
                fun y => f (ρ * x + s * y) * stdGaussPdf ((s * y) / s) := by
              ext y; rw [mul_div_cancel_left₀ y hs_pos.ne']
            rw [heq, hmul, smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)]
          have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
            (fun w : ℝ => f w * stdGaussPdf ((w - ρ * x) / s)) (ρ * x)
          have h2 : (∫ z : ℝ, f (ρ * x + z) * stdGaussPdf (z / s)) =
              ∫ w : ℝ, f w * stdGaussPdf ((w - ρ * x) / s) := by
            refine Eq.trans ?_ hshift
            congr 1; ext z; rw [add_sub_cancel_left]
          rw [h1, h2, mul_comm (s⁻¹ * _), ← mul_assoc, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          dsimp only [K]; rw [div_eq_mul_inv]; ring
        have hlhs : ∫ x, (∫ y, u x * v (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
            ∫ x, ∫ w, u x * v w * K x w :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => hinner_cov (fun w => u x * v w) x)
        have hrhs : ∫ w, (∫ y, v w * u (ρ * w + s * y) * stdGaussPdf y) * stdGaussPdf w =
            ∫ w, ∫ x, u x * v w * K x w := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          dsimp only; rw [hinner_cov (fun x => v w * u x) w]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hK_symm w x]; ring)
        rw [hlhs, hrhs, MeasureTheory.integral_integral_swap hint_K]
    have hproj : ∀ {u : ℝ → ℝ} {Cu : ℝ}, 0 ≤ Cu → Continuous u → (∀ x, |u x| ≤ Cu * (1 + x ^ 2)) →
        ∀ a0 a2 : ℝ,
        ∫ x, (∫ y, u x * (a0 + a2 * hermite2 (ρ * x + s * y)) * stdGaussPdf y) * stdGaussPdf x =
          a0 * (∫ x, u x * stdGaussPdf x) + a2 * ρ ^ 2 * (∫ x, u x * hermite2 x * stdGaussPdf x) := by
      intro u Cu hCu huc hub a0 a2
      have hstep : ∀ x : ℝ, (∫ y, u x * (a0 + a2 * hermite2 (ρ * x + s * y)) * stdGaussPdf y) * stdGaussPdf x =
          (a0 * (u x * stdGaussPdf x)) + (a2 * ρ ^ 2) * (u x * hermite2 x * stdGaussPdf x) := by
        intro x
        have hf : (fun y => u x * (a0 + a2 * hermite2 (ρ * x + s * y)) * stdGaussPdf y) =
            fun y => (u x * a0) * stdGaussPdf y + (u x * a2) * (hermite2 (ρ * x + s * y) * stdGaussPdf y) := by
          ext y; ring
        have hi1 := integrable_stdGaussPdf.const_mul (u x * a0)
        have hi2 : Integrable (fun y => (u x * a2) * (hermite2 (ρ * x + s * y) * stdGaussPdf y)) :=
          (integrable_mehler_inner (c := u x * a2) (x := x) hρ (Cv := 1) zero_le_one hh2_cont
            (fun y => by simpa [one_mul] using hh2_bd y)).congr
            (Filter.Eventually.of_forall fun y => by ring)
        rw [hf, integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_stdGaussPdf,
            cond_expect_hermite2 hρ x]; ring
      simp_rw [hstep]
      have hiu : Integrable (fun x => u x * stdGaussPdf x) :=
        integrable_quad_mul_stdGaussPdf (M := Cu) huc (fun x =>
          (hub x).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hCu))
      have hiuh : Integrable (fun x => u x * hermite2 x * stdGaussPdf x) :=
        integrable_quad_mul_stdGaussPdf (M := Cu) (huc.mul hh2_cont)
          (fun x => by rw [abs_mul]; exact (mul_le_mul (hub x) (hh2_bd x) (abs_nonneg _) (by positivity)).trans_eq (by ring))
      rw [integral_add (hiu.const_mul a0) (hiuh.const_mul (a2 * ρ ^ 2)),
          integral_const_mul, integral_const_mul]
    have hlin_bd : ∀ (a0 a2 x : ℝ), |a0 + a2 * hermite2 x| ≤ (|a0| + |a2|) * (1 + x ^ 2) := fun a0 a2 x => by
      have h1 := abs_add_le a0 (a2 * hermite2 x)
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hh2_bd x) (abs_nonneg a2)
      nlinarith [h1, h2, sq_nonneg x, abs_nonneg a0]
    have hsplit1 : ∫ x, (∫ y, z₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
        (∫ x, (∫ y, (f01 + f21 * hermite2 x) * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) +
        (∫ x, (∫ y, r₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x) := by
      have hpA := integrable_mehler_pair hρ (u := fun x => f01 + f21 * hermite2 x) (v := z₂)
        (Cu := |f01| + |f21|) (Cv := 1) (by positivity) zero_le_one
        (continuous_const.add (continuous_const.mul hh2_cont)) (hlin_bd f01 f21)
        hc2 (fun x => by have := hb2 x; nlinarith [sq_nonneg x])
      have hpB := integrable_mehler_pair hρ (Cu := 1 + |f01| + |f21|) (Cv := 1) (by positivity) zero_le_one
        hcr1 hbr1 hc2 (fun x => by have := hb2 x; nlinarith [sq_nonneg x])
      rw [← integral_add hpA hpB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [← add_mul]
      have hiA := integrable_mehler_inner (c := f01 + f21 * hermite2 x) (x := x) hρ (Cv := 1) zero_le_one hc2 (fun y => by have := hb2 y; nlinarith [sq_nonneg y])
      have hiB := integrable_mehler_inner (c := r₁ x) (x := x) hρ (Cv := 1) zero_le_one hc2 (fun y => by have := hb2 y; nlinarith [sq_nonneg y])
      rw [← integral_add hiA hiB]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only [r₁]; ring)
    have htermA : ∫ x, (∫ y, (f01 + f21 * hermite2 x) * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
        f01 * f02 + f21 * f22 * ρ ^ 2 := by
      rw [hswap (u := fun x => f01 + f21 * hermite2 x) (v := z₂) (Cu := |f01| + |f21|) (Cv := 1)
        (by positivity) zero_le_one
        (continuous_const.add (continuous_const.mul hh2_cont)) (hlin_bd f01 f21)
        (fun x => by simp [hermite2])
        hc2 (fun x => by have := hb2 x; nlinarith [sq_nonneg x]) he2]
      rw [hproj (Cu := 1) zero_le_one hc2 (fun x => by have := hb2 x; nlinarith [sq_nonneg x]) f01 f21]
      dsimp only [f02, f22]; ring
    have htermB : ∫ x, (∫ y, r₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x = covR := by
      have hp1 := integrable_mehler_pair hρ (u := r₁) (v := fun y => f02 + f22 * hermite2 y)
        (Cu := 1 + |f01| + |f21|) (Cv := |f02| + |f22|) (by positivity) (by positivity)
        hcr1 hbr1 (continuous_const.add (continuous_const.mul hh2_cont)) (hlin_bd f02 f22)
      have hp2 := integrable_mehler_pair hρ (Cu := 1 + |f01| + |f21|) (Cv := 1 + |f02| + |f22|) (by positivity) (by positivity)
        hcr1 hbr1 hcr2 hbr2
      have hsp : ∫ x, (∫ y, r₁ x * z₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x =
          (∫ x, (∫ y, r₁ x * (f02 + f22 * hermite2 (ρ * x + s * y)) * stdGaussPdf y) * stdGaussPdf x) + covR := by
        dsimp only [covR]; rw [← integral_add hp1 hp2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [← add_mul]
        have hi1 := integrable_mehler_inner (c := r₁ x) (x := x) hρ (v := fun y => f02 + f22 * hermite2 y) (Cv := |f02| + |f22|) (by positivity)
          (continuous_const.add (continuous_const.mul hh2_cont)) (hlin_bd f02 f22)
        have hi2 := integrable_mehler_inner (c := r₁ x) (x := x) hρ (Cv := 1 + |f02| + |f22|) (by positivity) hcr2 hbr2
        rw [← integral_add hi1 hi2]
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only [r₂]; ring)
      rw [hsp, hproj (Cu := 1 + |f01| + |f21|) (by positivity) hcr1 hbr1 f02 f22, ho1.1, ho1.2.1]; ring
    rw [hsplit1, htermA, htermB]
  simp_rw [hinner_exp]
  rw [integral_add (iSub hiz1sq (hpair_z1_z2.const_mul 2)) hpair_z2sq',
      integral_sub hiz1sq (hpair_z1_z2.const_mul 2), integral_const_mul,
      hm_z2sq, hcross, ho1.2.2, ho2.2.2]
  ring

private def B4BinValid (b : Nat × Nat × Int × Int × Int × Int × Int × Int) : Prop :=
  ∀ c : ℝ, 0 < c → (b.1 : ℝ) / 10000 ≤ c → c ≤ (b.2.1 : ℝ) / 10000 →
    let z := b4Clamped c
    let f0 := ∫ x, z x * stdGaussPdf x
    let f2 := ∫ x, z x * hermite2 x * stdGaussPdf x
    let rsq := ∫ x, (z x - f0 - f2 * hermite2 x) ^ 2 * stdGaussPdf x
    (b.2.2.1 : ℝ) / 1000000 ≤ f0 ∧ f0 ≤ (b.2.2.2.1 : ℝ) / 1000000 ∧
    (b.2.2.2.2.1 : ℝ) / 1000000 ≤ f2 ∧ f2 ≤ (b.2.2.2.2.2.1 : ℝ) / 1000000 ∧
    0 ≤ (b.2.2.2.2.2.2.2 : ℝ) / 1000000 ∧ (b.2.2.2.2.2.2.2 : ℝ) / 1000000 ≤ Real.sqrt rsq

private lemma b4BinTable_all_valid : ∀ b ∈ b4BinTable, B4BinValid b := by
  have hwalk : ∀ (segs : List B4Seg),
      b4CheckSegChain 0 segs = true →
      (∀ s ∈ segs, B4SegValid s) →
      (∀ r ∈ b4CGridTable, (decide (r.1 == 0) || segs.all (fun s => b4SegOkForShi s (-(r.2.1 : Int)))) = true) →
      ∀ (c0 : Nat × Nat × Nat) (cs : List (Nat × Nat × Nat))
      (bs : List (Nat × Nat × Int × Int × Int × Int × Int × Int)),
      (∀ r ∈ c0 :: cs, r ∈ b4CGridTable) →
      b4CheckCGridStruct (c0 :: cs) = true →
      b4CheckBinSliceLoop segs c0 cs bs = true →
      ∀ b ∈ bs, B4BinValid b := by
    intro segs hchain hval hok_all c0 cs
    induction cs generalizing c0 with
    | nil =>
      intro bs _ _ hloop b hb
      cases bs with
      | nil => cases hb
      | cons _ _ => simp [b4CheckBinSliceLoop] at hloop
    | cons c1 crest ih =>
      intro bs hsub hstr hloop b hb
      cases bs with
      | nil => simp [b4CheckBinSliceLoop] at hloop
      | cons b0 brest =>
        simp only [b4CheckCGridStruct, Bool.and_eq_true, decide_eq_true_eq] at hstr
        simp only [b4CheckBinSliceLoop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hloop
        rcases List.mem_cons.mp hb with hb_eq | hb_rest
        · subst hb_eq
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, hs_nn⟩, hs_sq⟩, _⟩ := hloop
          intro c hc_pos hc_lo hc_hi
          have hc0_mem : c0 ∈ b4CGridTable := hsub c0 (List.mem_cons_self ..)
          have hc1_mem : c1 ∈ b4CGridTable := hsub c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hc1_pos : 0 < c1.1 := by omega
          have hcg1 := b4CGrid_sound c1 hc1_mem hc1_pos
          have hhi : Real.log c / 2 ≤ ((-(c1.2.1 : Int) : Int) : ℝ) / (b4GSc : ℝ) := by
            have hlog_le : Real.log c ≤ Real.log ((c1.1 : ℝ) / 10000) :=
              Real.log_le_log hc_pos (by rw [← hb2]; exact hc_hi)
            rw [Int.cast_neg, Int.cast_natCast]
            linarith only [hlog_le, hcg1.2]
          let sloI : Int := if c0.1 = 0 then -10 * b4GSc else -(c0.2.2 : Int)
          have hlo : (sloI : ℝ) / (b4GSc : ℝ) ≤ Real.log c / 2 ∨ sloI = -10 * b4GSc := by
            dsimp only [sloI]
            by_cases hz : c0.1 = 0
            · right; simp [hz]
            · left
              simp only [hz, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
              have hc0_pos : 0 < c0.1 := Nat.pos_of_ne_zero hz
              have hcg0 := b4CGrid_sound c0 hc0_mem hc0_pos
              have hlog_ge : Real.log ((c0.1 : ℝ) / 10000) ≤ Real.log c :=
                Real.log_le_log (by positivity) (by rw [← hb1]; exact hc_lo)
              linarith only [hlog_ge, hcg0.1]
          have hok_shi : ∀ s ∈ segs, b4SegOkForShi s (-(c1.2.1 : Int)) = true := by
            have hall := hok_all c1 hc1_mem
            have hne1 : decide (c1.1 == 0) = false := by simp only [decide_eq_false_iff_not, beq_iff_eq]; omega
            rw [hne1, Bool.false_or] at hall
            exact List.all_eq_true.mp hall
          have hev := b4EvalBin_sound segs hchain hval hlo hhi hok_shi
          dsimp only at hev ⊢
          rw [he1, he2, he3, he4]
          have hs_nnR : (0 : ℝ) ≤ (b.2.2.2.2.2.2.2 : ℝ) / 1000000 :=
            div_nonneg (by exact_mod_cast hs_nn) (by norm_num)
          have hs_le : (b.2.2.2.2.2.2.2 : ℝ) / 1000000 ≤
              Real.sqrt (∫ x, (b4Clamped c x - (∫ x, b4Clamped c x * stdGaussPdf x) -
                (∫ x, b4Clamped c x * hermite2 x * stdGaussPdf x) * hermite2 x) ^ 2 * stdGaussPdf x) := by
            refine Real.le_sqrt_of_sq_le ?_
            have hsqR : ((b.2.2.2.2.2.2.2 : ℝ) * (b.2.2.2.2.2.2.2 : ℝ)) ≤
                (b.2.2.2.2.2.2.1 : ℝ) * 1000000 := by exact_mod_cast hs_sq
            have h1 : ((b.2.2.2.2.2.2.2 : ℝ) / 1000000) ^ 2 ≤ (b.2.2.2.2.2.2.1 : ℝ) / 1000000 := by
              rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
              nlinarith only [hsqR]
            rw [he5] at h1
            exact h1.trans hev.2.2.2.2
          exact ⟨hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1, hs_nnR, hs_le⟩
        · exact ih c1 brest (fun r hr => hsub r (List.mem_cons_of_mem _ hr)) hstr.2 hloop.2 b hb_rest
  cases hcg : b4CGridTable with
  | nil =>
    have hstr := b4CGrid_struct_ok
    rw [hcg] at hstr; simp [b4CheckCGridStruct] at hstr
  | cons c0 cs =>
    have hstr := b4CGrid_struct_ok
    have hall := b4CheckBins_all
    rw [hcg] at hstr hall
    exact hwalk b4SegsLit b4SegChain_ok b4SegsLit_valid (List.all_eq_true.mp b4Segs_ok_for_cgrid)
      c0 cs b4BinTable (fun r hr => by rw [hcg]; exact hr) hstr hall

private lemma b4CheckGridPair_mem {xs ys : List (Nat × Nat × Int × Int × Int × Int × Int × Int)}
    {mul tgt : Int} (h : b4CheckGridPair xs ys mul tgt = true)
    {a b : Nat × Nat × Int × Int × Int × Int × Int × Int} (ha : a ∈ xs) (hb : b ∈ ys) :
    tgt ≤ mul * b4GridKIntLB a b := by
  have h1 := List.all_eq_true.mp h a ha
  exact of_decide_eq_true (List.all_eq_true.mp h1 b hb)

theorem b4_two_tier_pair_lb {c₁ c₂ ρ : ℝ}
    (hc1_0 : 0 < c₁) (_hc1_1 : c₁ ≤ 1)
    (hc2_0 : 0 < c₂) (hc2_1 : c₂ ≤ 1)
    (hρ : ρ ^ 2 ≤ 1) :
    let s := Real.sqrt (1 - ρ ^ 2)
    let V := c2pt (Real.log (10 / 3)) * ρ ^ 2 *
      ∫ x : ℝ, (∫ y : ℝ, (b4Clamped c₁ x - b4Clamped c₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x
    ((3300 / 10000 ≤ c₁ ∧ c₁ ≤ 4100 / 10000) → (3300 / 10000 ≤ c₂ ∧ c₂ ≤ 4100 / 10000) →
      3 / 4 < ρ ^ 2 → ((60500 : ℝ) / 1000000) * (1 - ρ ^ 2) ≤ V) ∧
    ((3300 / 10000 ≤ c₁ ∧ c₁ ≤ 4100 / 10000) → ρ ^ 2 ≤ 3 / 4 →
      ((20100 : ℝ) / 1000000) * ρ ^ 2 ≤ V) ∧
    ((2890 / 10000 ≤ c₁ ∧ c₁ ≤ 4780 / 10000) → (2890 / 10000 ≤ c₂ ∧ c₂ ≤ 4780 / 10000) →
      3 / 4 < ρ ^ 2 → ((57500 : ℝ) / 1000000) * (1 - ρ ^ 2) ≤ V) ∧
    ((2890 / 10000 ≤ c₁ ∧ c₁ ≤ 4780 / 10000) → ρ ^ 2 ≤ 3 / 4 →
      ((18500 : ℝ) / 1000000) * ρ ^ 2 ≤ V) := by
  intro s V
  set z₁ := b4Clamped c₁; set z₂ := b4Clamped c₂
  set f01 := ∫ x, z₁ x * stdGaussPdf x; set f21 := ∫ x, z₁ x * hermite2 x * stdGaussPdf x
  set f02 := ∫ x, z₂ x * stdGaussPdf x; set f22 := ∫ x, z₂ x * hermite2 x * stdGaussPdf x
  set r₁ := fun x => z₁ x - f01 - f21 * hermite2 x
  set r₂ := fun x => z₂ x - f02 - f22 * hermite2 x
  set r1sq := ∫ x, r₁ x ^ 2 * stdGaussPdf x
  set r2sq := ∫ x, r₂ x ^ 2 * stdGaussPdf x
  set covR := ∫ x, (∫ y, r₁ x * r₂ (ρ * x + s * y) * stdGaussPdf y) * stdGaussPdf x
  have hr1_nn : 0 ≤ r1sq := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
  have hr2_nn : 0 ≤ r2sq := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (stdGaussPdf_pos x).le
  have hf2_prod_nn : 0 ≤ f21 * f22 := mul_nonneg (b4Clamped_f2_nonneg c₁) (b4Clamped_f2_nonneg c₂)
  have hcov_abs := mehler_even_continuous_bounded_cov_le_rho4 hρ zero_le_one zero_le_one
    (b4Clamped_continuous c₁) (b4Clamped_abs_le_one c₁) (b4Clamped_even c₁)
    (b4Clamped_continuous c₂) (b4Clamped_abs_le_one c₂) (b4Clamped_even c₂)
  have hcov : covR ≤ (ρ ^ 2) ^ 2 * Real.sqrt (r1sq * r2sq) := by
    have h1 := (le_abs_self covR).trans hcov_abs
    have hp : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
    rwa [hp] at h1
  have hid := mehler_2d_diff_sq_identity hρ
    (b4Clamped_continuous c₁) (b4Clamped_abs_le_one c₁) (b4Clamped_even c₁)
    (b4Clamped_continuous c₂) (b4Clamped_abs_le_one c₂) (b4Clamped_even c₂)
  have hklb := mehler_diff_sq_ge_klb (f01 := f01) (f21 := f21) (f02 := f02) (f22 := f22) hr1_nn hr2_nn hcov
  have h2t := two_tier_edge_lb (sq_term := (f01 - f02) ^ 2 + (f21 - f22) ^ 2 + (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2)
    (f2_prod := f21 * f22) (r_geom := Real.sqrt (r1sq * r2sq))
    (by positivity) hf2_prod_nn (Real.sqrt_nonneg _) (sq_nonneg ρ) hρ
  set K_base := ((f01 - f02) ^ 2 + (f21 - f22) ^ 2 + (Real.sqrt r1sq - Real.sqrt r2sq) ^ 2) +
    2 * (f21 * f22) * (1 / 4) + 2 * Real.sqrt (r1sq * r2sq) * (7 / 16)
  have hc2_nn : 0 ≤ c2pt (Real.log (10 / 3)) := le_trans (by norm_num) c2pt_log_ten_thirds_ge
  have hV_light : ∀ {b₁ b₂}, b₁ ∈ b4BinTable → (b₁.1 : ℝ) / 10000 ≤ c₁ → c₁ ≤ (b₁.2.1 : ℝ) / 10000 →
      b₂ ∈ b4BinTable → (b₂.1 : ℝ) / 10000 ≤ c₂ → c₂ ≤ (b₂.2.1 : ℝ) / 10000 →
      ρ ^ 2 ≤ 3 / 4 → (b4GridKIntLB b₁ b₂ : ℝ) / (16 * (1000000000000000000 : ℝ)) * ρ ^ 2 ≤ V := by
    intro b₁ b₂ hb1 h1lo h1hi hb2 h2lo h2hi hle
    obtain ⟨hf01L, hf01H, hf21L, hf21H, hs1_nn, hs1⟩ := b4BinTable_all_valid b₁ hb1 c₁ hc1_0 h1lo h1hi
    obtain ⟨hf02L, hf02H, hf22L, hf22H, hs2_nn, hs2⟩ := b4BinTable_all_valid b₂ hb2 c₂ hc2_0 h2lo h2hi
    have hgrid := b4GridKIntLB_sound hf01L hf01H hf21L hf21H hs1_nn hs1 hf02L hf02H hf22L hf22H hs2_nn hs2 hr1_nn hr2_nn hf2_prod_nn
    have h1 := h2t.1 hle
    have h2 : ρ ^ 2 * K_base ≤ ρ ^ 2 * ∫ x, (∫ y, (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x := by
      rw [hid]; exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hklb]) (sq_nonneg ρ))
    have h3 := mul_le_mul_of_nonneg_left h2 hc2_nn
    have h4 := mul_le_mul_of_nonneg_right hgrid (sq_nonneg ρ)
    have he1 : c2pt (Real.log (10 / 3)) * K_base * ρ ^ 2 = c2pt (Real.log (10 / 3)) * (ρ ^ 2 * K_base) := by ring
    have he2 : c2pt (Real.log (10 / 3)) * (ρ ^ 2 * ∫ x, (∫ y, (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x) = V := by
      dsimp only [V, z₁, z₂]; ring
    exact h4.trans (he1 ▸ h3.trans_eq he2)
  have hV_heavy : ∀ {b₁ b₂}, b₁ ∈ b4BinTable → (b₁.1 : ℝ) / 10000 ≤ c₁ → c₁ ≤ (b₁.2.1 : ℝ) / 10000 →
      b₂ ∈ b4BinTable → (b₂.1 : ℝ) / 10000 ≤ c₂ → c₂ ≤ (b₂.2.1 : ℝ) / 10000 →
      3 / 4 < ρ ^ 2 → 3 * ((b4GridKIntLB b₁ b₂ : ℝ) / (16 * (1000000000000000000 : ℝ))) * (1 - ρ ^ 2) ≤ V := by
    intro b₁ b₂ hb1 h1lo h1hi hb2 h2lo h2hi hgt
    obtain ⟨hf01L, hf01H, hf21L, hf21H, hs1_nn, hs1⟩ := b4BinTable_all_valid b₁ hb1 c₁ hc1_0 h1lo h1hi
    obtain ⟨hf02L, hf02H, hf22L, hf22H, hs2_nn, hs2⟩ := b4BinTable_all_valid b₂ hb2 c₂ hc2_0 h2lo h2hi
    have hgrid := b4GridKIntLB_sound hf01L hf01H hf21L hf21H hs1_nn hs1 hf02L hf02H hf22L hf22H hs2_nn hs2 hr1_nn hr2_nn hf2_prod_nn
    have h1 := h2t.2 hgt
    have h2 : 3 * (1 - ρ ^ 2) * K_base ≤ ρ ^ 2 * ∫ x, (∫ y, (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x := by
      rw [hid]; exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hklb]) (sq_nonneg ρ))
    have h3 := mul_le_mul_of_nonneg_left h2 hc2_nn
    have h4 := mul_le_mul_of_nonneg_right hgrid (show 0 ≤ 3 * (1 - ρ ^ 2) by linarith only [hρ])
    have he0 : 3 * ((b4GridKIntLB b₁ b₂ : ℝ) / (16 * (1000000000000000000 : ℝ))) * (1 - ρ ^ 2) =
        (b4GridKIntLB b₁ b₂ : ℝ) / (16 * (1000000000000000000 : ℝ)) * (3 * (1 - ρ ^ 2)) := by ring
    have he1 : c2pt (Real.log (10 / 3)) * K_base * (3 * (1 - ρ ^ 2)) =
        c2pt (Real.log (10 / 3)) * (3 * (1 - ρ ^ 2) * K_base) := by ring
    have he2 : c2pt (Real.log (10 / 3)) * (ρ ^ 2 * ∫ x, (∫ y, (z₁ x - z₂ (ρ * x + s * y)) ^ 2 * stdGaussPdf y) * stdGaussPdf x) = V := by
      dsimp only [V, z₁, z₂]; ring
    exact he0.symm ▸ h4.trans (he1 ▸ h3.trans_eq he2)
  obtain ⟨b2_all, hb2_all, hb2_lo, hb2_hi⟩ :=
    binChain_covers (by omega) b4BinTable_chain_ok (by norm_num; exact hc2_0.le) (by norm_num; exact hc2_1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc1M hc2M hgt
    obtain ⟨b1, hb1, h1lo, h1hi⟩ := binChain_covers (c := c₁) (by omega) b4GridBinsM_chain_ok (by linarith only [hc1M.1]) (by linarith only [hc1M.2])
    obtain ⟨b2, hb2, h2lo, h2hi⟩ := binChain_covers (c := c₂) (by omega) b4GridBinsM_chain_ok (by linarith only [hc2M.1]) (by linarith only [hc2M.2])
    have hpair : (968000000000000000 : ℝ) ≤ 3 * (b4GridKIntLB b1 b2 : ℝ) := by
      exact_mod_cast b4CheckGridPair_mem b4Grid_kinM_ok hb1 hb2
    have hlb : (60500 : ℝ) / 1000000 ≤ 3 * ((b4GridKIntLB b1 b2 : ℝ) / (16 * (1000000000000000000 : ℝ))) := by
      linarith only [hpair]
    exact (mul_le_mul_of_nonneg_right hlb (by linarith only [hρ])).trans
      (hV_heavy (List.mem_of_mem_filter hb1) h1lo h1hi (List.mem_of_mem_filter hb2) h2lo h2hi hgt)
  · intro hc1M hle
    obtain ⟨b1, hb1, h1lo, h1hi⟩ := binChain_covers (c := c₁) (by omega) b4GridBinsM_chain_ok (by linarith only [hc1M.1]) (by linarith only [hc1M.2])
    have hpairI : (321600000000000000 : Int) ≤ 1 * b4GridKIntLB b1 b2_all := by
      have hsp : b1 ∈ b4GridBinsM.take 40 ∨ b1 ∈ b4GridBinsM.drop 40 := by
        rw [← List.mem_append, List.take_append_drop]; exact hb1
      rcases hsp with h | h
      · exact b4CheckGridPair_mem b4Grid_koutM_0 h hb2_all
      · exact b4CheckGridPair_mem b4Grid_koutM_1 h hb2_all
    have hpair : (321600000000000000 : ℝ) ≤ (b4GridKIntLB b1 b2_all : ℝ) := by
      have : (321600000000000000 : ℝ) ≤ 1 * (b4GridKIntLB b1 b2_all : ℝ) := by exact_mod_cast hpairI
      linarith only [this]
    have hlb : (20100 : ℝ) / 1000000 ≤ (b4GridKIntLB b1 b2_all : ℝ) / (16 * (1000000000000000000 : ℝ)) := by
      linarith only [hpair]
    exact (mul_le_mul_of_nonneg_right hlb (sq_nonneg ρ)).trans
      (hV_light (List.mem_of_mem_filter hb1) h1lo h1hi hb2_all hb2_lo hb2_hi hle)
  · intro hc1O hc2O hgt
    obtain ⟨b1, hb1, h1lo, h1hi⟩ := binChain_covers (c := c₁) (by omega) b4GridBinsO_chain_ok (by linarith only [hc1O.1]) (by linarith only [hc1O.2])
    obtain ⟨b2, hb2, h2lo, h2hi⟩ := binChain_covers (c := c₂) (by omega) b4GridBinsO_chain_ok (by linarith only [hc2O.1]) (by linarith only [hc2O.2])
    have hpairI : (920000000000000000 : Int) ≤ 3 * b4GridKIntLB b1 b2 := by
      have hsp : b1 ∈ b4GridBinsO.take 95 ∨ b1 ∈ b4GridBinsO.drop 95 := by
        rw [← List.mem_append, List.take_append_drop]; exact hb1
      rcases hsp with h | h
      · exact b4CheckGridPair_mem b4Grid_kinO_0 h hb2
      · exact b4CheckGridPair_mem b4Grid_kinO_1 h hb2
    have hpair : (920000000000000000 : ℝ) ≤ 3 * (b4GridKIntLB b1 b2 : ℝ) := by exact_mod_cast hpairI
    have hlb : (57500 : ℝ) / 1000000 ≤ 3 * ((b4GridKIntLB b1 b2 : ℝ) / (16 * (1000000000000000000 : ℝ))) := by
      linarith only [hpair]
    exact (mul_le_mul_of_nonneg_right hlb (by linarith only [hρ])).trans
      (hV_heavy (List.mem_of_mem_filter hb1) h1lo h1hi (List.mem_of_mem_filter hb2) h2lo h2hi hgt)
  · intro hc1O hle
    obtain ⟨b1, hb1, h1lo, h1hi⟩ := binChain_covers (c := c₁) (by omega) b4GridBinsO_chain_ok (by linarith only [hc1O.1]) (by linarith only [hc1O.2])
    have hpairI : (296000000000000000 : Int) ≤ 1 * b4GridKIntLB b1 b2_all := by
      have hsp1 : b1 ∈ b4GridBinsO.take 64 ∨ b1 ∈ b4GridBinsO.drop 64 := by
        rw [← List.mem_append, List.take_append_drop]; exact hb1
      rcases hsp1 with h | h
      · exact b4CheckGridPair_mem b4Grid_koutO_0 h hb2_all
      · have hsp2 : b1 ∈ (b4GridBinsO.drop 64).take 64 ∨ b1 ∈ (b4GridBinsO.drop 64).drop 64 := by
          rw [← List.mem_append, List.take_append_drop]; exact h
        rcases hsp2 with h2 | h2
        · exact b4CheckGridPair_mem b4Grid_koutO_1 h2 hb2_all
        · rw [List.drop_drop] at h2
          exact b4CheckGridPair_mem b4Grid_koutO_2 h2 hb2_all
    have hpair : (296000000000000000 : ℝ) ≤ (b4GridKIntLB b1 b2_all : ℝ) := by
      have : (296000000000000000 : ℝ) ≤ 1 * (b4GridKIntLB b1 b2_all : ℝ) := by exact_mod_cast hpairI
      linarith only [this]
    have hlb : (18500 : ℝ) / 1000000 ≤ (b4GridKIntLB b1 b2_all : ℝ) / (16 * (1000000000000000000 : ℝ)) := by
      linarith only [hpair]
    exact (mul_le_mul_of_nonneg_right hlb (sq_nonneg ρ)).trans
      (hV_light (List.mem_of_mem_filter hb1) h1lo h1hi hb2_all hb2_lo hb2_hi hle)

end ReverseBrunnMinkowskiLB
