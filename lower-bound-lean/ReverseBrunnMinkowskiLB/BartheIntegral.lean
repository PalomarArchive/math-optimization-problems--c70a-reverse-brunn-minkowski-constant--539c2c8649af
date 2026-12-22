module

public import ReverseBrunnMinkowskiLB.BallBarthe
public import ReverseBrunnMinkowskiLB.Truncation
public import ReverseBrunnMinkowskiLB.ScalarC2pt
public import ReverseBrunnMinkowskiLB.GaussianMehler
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.RBMAsymptotics


open scoped BigOperators Matrix
open Real MeasureTheory Finset

public section

namespace ReverseBrunnMinkowskiLB

theorem exp_neg_abs_tMap (s : ℝ) :
    Real.exp (-|tMap s|) = 2 * stdNormTail |s| := by
  by_cases hs : 0 ≤ s
  · have hpos : 0 < 2 * stdNormTail s := mul_pos (by norm_num) (stdNormTail_pos s)
    have hle1 : 2 * stdNormTail s ≤ 1 := by linarith [stdNormTail_le_half hs]
    have ht_nn : 0 ≤ tMap s := by
      unfold tMap; simp only [hs, ↓reduceIte]
      linarith [Real.log_nonpos hpos.le hle1]
    rw [abs_of_nonneg ht_nn, abs_of_nonneg hs]
    unfold tMap; simp only [hs, ↓reduceIte, neg_neg]
    exact Real.exp_log hpos
  · have hsn : s < 0 := lt_of_not_ge hs
    have hpos : 0 < 2 * stdNormTail (-s) := mul_pos (by norm_num) (stdNormTail_pos (-s))
    have hle1 : 2 * stdNormTail (-s) ≤ 1 := by linarith [stdNormTail_le_half (by linarith : 0 ≤ -s)]
    have ht_np : tMap s ≤ 0 := by
      unfold tMap; simp only [hs, ↓reduceIte]
      exact Real.log_nonpos hpos.le hle1
    rw [abs_of_nonpos ht_np, abs_of_neg hsn]
    unfold tMap; simp only [hs, ↓reduceIte, neg_neg]
    exact Real.exp_log hpos

theorem exp_neg_abs_tMap_eq_div (s : ℝ) :
    Real.exp (-|tMap s|) = 2 * stdGaussPdf s / invMills s := by
  rw [exp_neg_abs_tMap]
  unfold invMills
  have hT := (stdNormTail_pos |s|).ne'
  field_simp [hT, (stdGaussPdf_pos s).ne']

@[expose] noncomputable def barthePsi {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ))
    (z : Fin k → ℝ) : Fin k → ℝ :=
  fun a => ∑ i : Fin n, c i * Real.sqrt (c i) * tMap (z ⬝ᵥ u i) * u i a

@[expose] noncomputable def gaussPdfK (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ k * Real.exp (-(∑ a : Fin k, z a ^ 2) / 2)

theorem parseval_frame_weight_sum {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) :
    ∑ i : Fin n, c i = (k : ℝ) := by
  have htr : Matrix.trace (∑ i : Fin n, c i • Matrix.vecMulVec (u i) (u i)) =
      Matrix.trace (1 : Matrix (Fin k) (Fin k) ℝ) := congrArg Matrix.trace hP.resolution
  rw [Matrix.trace_one, Fintype.card_fin] at htr
  rw [← htr]
  symm
  change ∑ a : Fin k, (∑ i : Fin n, c i • Matrix.vecMulVec (u i) (u i)) a a = ∑ i : Fin n, c i
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hu : ∑ a : Fin k, u i a * u i a = 1 := by
    simpa [sq] using hP.u_norm_sq i
  calc ∑ a : Fin k, c i * (u i a * u i a)
      = c i * ∑ a : Fin k, u i a * u i a := (Finset.mul_sum _ _ _).symm
    _ = c i * 1 := by rw [hu]
    _ = c i := mul_one _

theorem prod_stdGaussPdf_rpow_eq {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (_hc : ∀ i, 0 < c i) (z : Fin k → ℝ) :
    ∏ i : Fin n, (stdGaussPdf (z ⬝ᵥ u i)) ^ (c i) = gaussPdfK k z := by
  have hsum_c : ∑ i : Fin n, c i = (k : ℝ) := parseval_frame_weight_sum hP
  have hquad : ∑ i : Fin n, c i * (z ⬝ᵥ u i) ^ 2 = ∑ a : Fin k, z a ^ 2 := by
    have h1 : star z ⬝ᵥ (∑ i : Fin n, c i • Matrix.vecMulVec (u i) (u i)).mulVec z =
        star z ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec z := by rw [hP.resolution]
    have hrhs : star z ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec z = ∑ a : Fin k, z a ^ 2 := by
      simp [dotProduct, sq]
    have hlhs : star z ⬝ᵥ (∑ i : Fin n, c i • Matrix.vecMulVec (u i) (u i)).mulVec z =
        ∑ i : Fin n, c i * (z ⬝ᵥ u i) ^ 2 := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        dotProduct_smul, smul_eq_mul, star_trivial]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hcomm : u i ⬝ᵥ z = z ⬝ᵥ u i := dotProduct_comm _ _
      rw [hcomm]; simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
    linarith
  have hpos_c : (0 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have hterm : ∀ i : Fin n, (stdGaussPdf (z ⬝ᵥ u i)) ^ (c i) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ (c i) * Real.exp (-(c i * (z ⬝ᵥ u i) ^ 2 / 2)) := by
    intro i; unfold stdGaussPdf
    rw [Real.mul_rpow hpos_c.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have h1 : ∏ i : Fin n, (Real.sqrt (2 * Real.pi))⁻¹ ^ (c i) = (Real.sqrt (2 * Real.pi))⁻¹ ^ k := by
    have hr : ∀ t : Finset (Fin n),
        ∏ i ∈ t, (Real.sqrt (2 * Real.pi))⁻¹ ^ (c i) =
          (Real.sqrt (2 * Real.pi))⁻¹ ^ (∑ i ∈ t, c i) := by
      intro t; induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hpos_c]
    rw [hr Finset.univ, hsum_c, Real.rpow_natCast]
  have h2 : ∏ i : Fin n, Real.exp (-(c i * (z ⬝ᵥ u i) ^ 2 / 2)) =
      Real.exp (-(∑ a : Fin k, z a ^ 2) / 2) := by
    rw [← Real.exp_sum]; congr 1
    rw [Finset.sum_neg_distrib]
    have : ∑ i : Fin n, c i * (z ⬝ᵥ u i) ^ 2 / 2 = (∑ i : Fin n, c i * (z ⬝ᵥ u i) ^ 2) / 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [div_eq_mul_inv])
    rw [this, hquad]; ring
  rw [h1, h2]; rfl

theorem barthe_integrand_identity {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hP : IsParsevalFrame c u) (hc : ∀ i, 0 < c i) (z : Fin k → ℝ) :
    let b : Fin n → ℝ := fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i)
    Real.exp (-(∑ i : Fin n, c i * |tMap (z ⬝ᵥ u i)|)) * (frameMat c u b).det =
      (2 : ℝ) ^ k * (∏ i : Fin n, (c i) ^ (c i / 2)) * gaussPdfK k z * Real.exp (phiDet c u b) := by
  intro b
  have hpos_det : 0 < (frameMat c u b).det :=
    (frameMat_posDef hP (fun i => mul_pos (Real.sqrt_pos.mpr (hc i)) (invMills_pos _))).det_pos
  have hexp_split : Real.exp (-(∑ i : Fin n, c i * |tMap (z ⬝ᵥ u i)|)) =
      ∏ i : Fin n, (Real.exp (-|tMap (z ⬝ᵥ u i)|)) ^ (c i) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.exp_mul]; congr 1; ring
  have hfac : ∀ i : Fin n, (Real.exp (-|tMap (z ⬝ᵥ u i)|)) ^ (c i) =
      (2 : ℝ) ^ (c i) * (stdGaussPdf (z ⬝ᵥ u i)) ^ (c i) *
      (c i) ^ (c i / 2) * (b i) ^ (-c i) := by
    intro i
    rw [exp_neg_abs_tMap_eq_div]
    have hpdf := (stdGaussPdf_pos (z ⬝ᵥ u i)).le
    have hm := invMills_pos (z ⬝ᵥ u i)
    have hsc := Real.sqrt_pos.mpr (hc i)
    have hsqrt_pow : (Real.sqrt (c i)) ^ (c i) = (c i) ^ (c i / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hc i).le]; congr 1; ring
    have hb_eq : (b i) ^ (-c i) = (Real.sqrt (c i)) ^ (-c i) * (invMills (z ⬝ᵥ u i)) ^ (-c i) :=
      Real.mul_rpow hsc.le hm.le
    rw [Real.div_rpow (by positivity) hm.le, Real.mul_rpow (by norm_num) hpdf, hb_eq, ← hsqrt_pow]
    have hcancel : (Real.sqrt (c i)) ^ (c i) * (Real.sqrt (c i)) ^ (-c i) = 1 := by
      rw [← Real.rpow_add hsc]; simp
    have hinv : (invMills (z ⬝ᵥ u i)) ^ (-c i) = ((invMills (z ⬝ᵥ u i)) ^ (c i))⁻¹ :=
      Real.rpow_neg hm.le (c i)
    rw [hinv]
    calc (2 : ℝ) ^ c i * stdGaussPdf (z ⬝ᵥ u i) ^ c i / invMills (z ⬝ᵥ u i) ^ c i
        = (2 : ℝ) ^ c i * stdGaussPdf (z ⬝ᵥ u i) ^ c i * 1 * (invMills (z ⬝ᵥ u i) ^ c i)⁻¹ := by ring
      _ = (2 : ℝ) ^ c i * stdGaussPdf (z ⬝ᵥ u i) ^ c i *
            ((Real.sqrt (c i)) ^ c i * (Real.sqrt (c i)) ^ (-c i)) * (invMills (z ⬝ᵥ u i) ^ c i)⁻¹ := by
          rw [hcancel]
      _ = _ := by ring
  rw [hexp_split]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have h2 : ∏ i : Fin n, (2 : ℝ) ^ (c i) = (2 : ℝ) ^ k := by
    have hr : ∀ t : Finset (Fin n),
        ∏ i ∈ t, (2 : ℝ) ^ (c i) = (2 : ℝ) ^ (∑ i ∈ t, c i) := by
      intro t; induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [hr Finset.univ, parseval_frame_weight_sum hP, Real.rpow_natCast]
  have hg : ∏ i : Fin n, (stdGaussPdf (z ⬝ᵥ u i)) ^ (c i) = gaussPdfK k z :=
    prod_stdGaussPdf_rpow_eq hP hc z
  have hb_prod : (∏ i : Fin n, (b i) ^ (-c i)) * (frameMat c u b).det = Real.exp (phiDet c u b) := by
    unfold phiDet
    rw [Real.exp_sub, Real.exp_log hpos_det, Real.exp_sum]
    have hden : ∏ i : Fin n, Real.exp (c i * Real.log (b i)) = ∏ i : Fin n, (b i) ^ (c i) :=
      Finset.prod_congr rfl (fun i _ => by
        rw [mul_comm, ← Real.rpow_def_of_pos (mul_pos (Real.sqrt_pos.mpr (hc i)) (invMills_pos _))])
    rw [hden, div_eq_mul_inv, mul_comm, ← Finset.prod_inv_distrib]
    congr 1; refine Finset.prod_congr rfl (fun i _ => ?_)
    exact Real.rpow_neg (mul_pos (Real.sqrt_pos.mpr (hc i)) (invMills_pos _)).le (c i)
  rw [h2, hg]
  calc (2 : ℝ) ^ k * gaussPdfK k z * (∏ i : Fin n, c i ^ (c i / 2)) *
        (∏ i : Fin n, b i ^ (-c i)) * (frameMat c u b).det
      = (2 : ℝ) ^ k * (∏ i : Fin n, c i ^ (c i / 2)) * gaussPdfK k z *
        ((∏ i : Fin n, b i ^ (-c i)) * (frameMat c u b).det) := by ring
    _ = _ := by rw [hb_prod]

theorem barthePsi_mem_scaled_proj {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hc : ∀ i, 0 < c i) (z : Fin k → ℝ) :
    let s := ∑ i : Fin n, c i * |tMap (z ⬝ᵥ u i)|
    ∃ x : Fin n → ℝ, ∑ i : Fin n, |x i| ≤ 1 ∧
      ∀ a : Fin k, barthePsi c u z a = s * ∑ i : Fin n, Real.sqrt (c i) * x i * u i a := by
  intro s
  by_cases hs : s = 0
  · refine ⟨0, by norm_num, fun a => ?_⟩
    have hall : ∀ i ∈ Finset.univ, c i * |tMap (z ⬝ᵥ u i)| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i).le (abs_nonneg _))).mp hs
    unfold barthePsi
    have hz : ∀ i : Fin n, tMap (z ⬝ᵥ u i) = 0 := fun i =>
      abs_eq_zero.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (hc i).ne')
    simp [hz, hs]
  · have hs_pos : 0 < s := lt_of_le_of_ne
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hc i).le (abs_nonneg _))) (Ne.symm hs)
    refine ⟨fun i => c i * tMap (z ⬝ᵥ u i) / s, ?_, ?_⟩
    · have : ∑ i : Fin n, |c i * tMap (z ⬝ᵥ u i) / s| =
          (∑ i : Fin n, c i * |tMap (z ⬝ᵥ u i)|) / s := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_div, abs_mul, abs_of_pos (hc i), abs_of_pos hs_pos, div_eq_mul_inv]
      rw [this]; exact le_of_eq (div_self hs_pos.ne')
    · intro a; unfold barthePsi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp [hs_pos.ne']

end ReverseBrunnMinkowskiLB
