module

public import ReverseBrunnMinkowskiLB.ZonotopeReduction
public import ReverseBrunnMinkowskiLB.TransferCert
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.MehlerEvenBound


open scoped BigOperators
open Real Filter Topology

public section

namespace ReverseBrunnMinkowskiLB

lemma tendsto_log_succ_div_nat :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : ∀ n : ℕ, 1 ≤ n → 0 ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) := by
    intro n hn
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.cast_nonneg n)
  have h2 : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 2 * (Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) := by
    intro n hn
    have hpos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hlog : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hsq : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
      have h1 : Real.log (Real.sqrt ((n : ℝ) + 1) ^ 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
        simp [Real.log_pow]
      rwa [Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])] at h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hsq]
    calc 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)
        ≤ 2 * Real.sqrt ((n : ℝ) + 1) / (n : ℝ) := by gcongr
      _ = 2 * (Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) := by ring
  have hup : Tendsto (fun n : ℕ => 2 * (Real.sqrt ((n : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) := by
    have hsq_le : ∀ n : ℕ, 1 ≤ n →
        Real.sqrt ((n : ℝ) + 1) / (n : ℝ) ≤ Real.sqrt 2 / Real.sqrt (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hnum : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt hsq1
      calc Real.sqrt ((n : ℝ) + 1) / (n : ℝ)
          ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) / (n : ℝ) := by gcongr
        _ = Real.sqrt 2 / Real.sqrt (n : ℝ) := by
            have hs : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hsn]; linarith
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun n : ℕ => Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hmid : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) :=
      squeeze_zero' (Eventually.of_forall (fun n => by positivity))
        (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hsq_le n hn) hzero
    simpa using hmid.const_mul 2
  exact squeeze_zero'
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact h1 n hn)
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact h2 n hn) hup

lemma tendsto_floor_div_exp :
    Tendsto (fun n : ℕ => (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ))
      atTop (nhds (Real.exp 1)⁻¹) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlo : ∀ᶠ n : ℕ in atTop,
      (Real.exp 1)⁻¹ - 1 / (n : ℝ) ≤ (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf : (n : ℝ) / Real.exp 1 - 1 < (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hdiv : ((n : ℝ) / Real.exp 1 - 1) / (n : ℝ) = (Real.exp 1)⁻¹ - 1 / (n : ℝ) := by
      field_simp [hn_pos.ne', he_pos.ne']
    rw [← hdiv]; exact div_le_div_of_nonneg_right hf.le hn_pos.le
  have hhi : ∀ᶠ n : ℕ in atTop,
      (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ) ≤ (Real.exp 1)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf : (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) ≤ (n : ℝ) / Real.exp 1 :=
      Nat.floor_le (by positivity)
    calc (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) / Real.exp 1) / (n : ℝ) := div_le_div_of_nonneg_right hf hn_pos.le
      _ = (Real.exp 1)⁻¹ := by field_simp [hn_pos.ne', he_pos.ne']
  have hlow_t : Tendsto (fun n : ℕ => (Real.exp 1)⁻¹ - 1 / (n : ℝ)) atTop (nhds (Real.exp 1)⁻¹) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t tendsto_const_nhds hlo hhi

theorem rbm_const_ge_120281_of_finite {C : ℝ} (hC : 0 < C)
    (hfin : ∀ᶠ n : ℕ in atTop,
      let t := (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
      (1 / ((n : ℝ) + 1)) *
        Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) ≤
        C ^ n) :
    (120281 : ℝ) / 100000 ≤ C := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv_ne : (Real.exp 1)⁻¹ ≠ 0 := inv_ne_zero he_pos.ne'
  have ht := tendsto_floor_div_exp
  have hlogt : Tendsto (fun n : ℕ => Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)))
      atTop (nhds (Real.log (Real.exp 1)⁻¹)) :=
    (Real.continuousAt_log hinv_ne).tendsto.comp ht
  have hlog_val : Real.log (Real.exp 1)⁻¹ = -1 := by
    rw [Real.log_inv, Real.log_exp]
  rw [hlog_val] at hlogt
  have hexp_lim :
      Tendsto (fun n : ℕ =>
        let t := (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
        (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t) -
          Real.log ((n : ℝ) + 1) / (n : ℝ))
        atTop (nhds (((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1))) := by
    have h1 := ((ht.neg.mul hlogt).sub (tendsto_const_nhds (x := 1 / (2 * Real.exp 1)))).add
      (ht.const_mul ((394 / 100000) / 2))
    have h2 := h1.sub tendsto_log_succ_div_nat
    have hlim_eq : -(Real.exp 1)⁻¹ * -1 - 1 / (2 * Real.exp 1) +
        (394 / 100000) / 2 * (Real.exp 1)⁻¹ - 0 =
        ((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1) := by
      field_simp [he_pos.ne']; ring
    rwa [hlim_eq] at h2
  have hlogC : ∀ᶠ n : ℕ in atTop,
      let t := (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
      (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t) -
        Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ Real.log C := by
    filter_upwards [hfin, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpos_l : 0 < (1 / ((n : ℝ) + 1)) *
        Real.exp ((n : ℝ) * (-((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) *
          Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) -
          1 / (2 * Real.exp 1) + (394 / 100000) / 2 * ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)))) :=
      by positivity
    have hlog := Real.log_le_log hpos_l hn
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        one_div, Real.log_inv, Real.log_pow] at hlog
    have := div_le_div_of_nonneg_right hlog hn_pos.le
    have hlhs : (-Real.log ((n : ℝ) + 1) + (n : ℝ) *
        (-((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) *
          Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) -
          1 / (2 * Real.exp 1) + (394 / 100000) / 2 * ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)))) / (n : ℝ) =
        (-((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) *
          Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) -
          1 / (2 * Real.exp 1) + (394 / 100000) / 2 * ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ))) -
          Real.log ((n : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hrhs : (n : ℝ) * Real.log C / (n : ℝ) = Real.log C := by
      field_simp [hn_pos.ne']
    rw [hlhs, hrhs] at this
    exact this
  have hlim_le : ((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1) ≤ Real.log C :=
    le_of_tendsto hexp_lim hlogC
  have hexp_le : Real.exp (((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1)) ≤ C := by
    calc Real.exp (((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1))
        ≤ Real.exp (Real.log C) := Real.exp_le_exp.mpr hlim_le
      _ = C := Real.exp_log hC
  exact exp_g0_target_gt.trans hexp_le

theorem rbm_const_ge_120281_of_finite_v2 {C : ℝ} (hC : 0 < C)
    (hfin : ∀ᶠ n : ℕ in atTop,
      let t := (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
      (1 / (Real.exp 1 * (n : ℝ) * ((n : ℝ) + 1))) *
        Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) ≤
        C ^ n) :
    (120281 : ℝ) / 100000 ≤ C := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv_ne : (Real.exp 1)⁻¹ ≠ 0 := inv_ne_zero he_pos.ne'
  have ht := tendsto_floor_div_exp
  have hlogt : Tendsto (fun n : ℕ => Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)))
      atTop (nhds (-1)) := by
    have h := (Real.continuousAt_log hinv_ne).tendsto.comp ht
    rwa [Real.log_inv, Real.log_exp] at h
  have hlog_pen : Tendsto (fun n : ℕ => (1 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_log_succ_div_nat.const_mul 2
    have hadd := h1.add h2
    simpa [add_div, mul_div_assoc] using hadd
  have hexp_lim :
      Tendsto (fun n : ℕ =>
        let t := (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
        (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t) -
          (1 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ))
        atTop (nhds (((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1))) := by
    have h1 := ((ht.neg.mul hlogt).sub (tendsto_const_nhds (x := 1 / (2 * Real.exp 1)))).add
      (ht.const_mul ((394 / 100000) / 2))
    have h2 := h1.sub hlog_pen
    have hlim_eq : -(Real.exp 1)⁻¹ * -1 - 1 / (2 * Real.exp 1) +
        (394 / 100000) / 2 * (Real.exp 1)⁻¹ - 0 =
        ((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1) := by
      field_simp [he_pos.ne']; ring
    rwa [hlim_eq] at h2
  have hlogC : ∀ᶠ n : ℕ in atTop,
      let t := (Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)
      (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t) -
        (1 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ) ≤ Real.log C := by
    filter_upwards [hfin, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hmono : (1 / (Real.exp 1 * ((n : ℝ) + 1) ^ 2)) *
        Real.exp ((n : ℝ) * (-((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) *
          Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) -
          1 / (2 * Real.exp 1) + (394 / 100000) / 2 * ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)))) ≤
        C ^ n := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hn
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have hlog := Real.log_le_log (by positivity) hmono
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        one_div, Real.log_inv, Real.log_mul he_pos.ne' (by positivity), Real.log_exp,
        Real.log_pow, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    have hlhs : (-(1 + (2 : ℝ) * Real.log ((n : ℝ) + 1)) + (n : ℝ) *
        (-((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) *
          Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) -
          1 / (2 * Real.exp 1) + (394 / 100000) / 2 * ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)))) / (n : ℝ) =
        (-((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) *
          Real.log ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ)) -
          1 / (2 * Real.exp 1) + (394 / 100000) / 2 * ((Nat.floor ((n : ℝ) / Real.exp 1) : ℝ) / (n : ℝ))) -
          (1 + 2 * Real.log ((n : ℝ) + 1)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hrhs : (n : ℝ) * Real.log C / (n : ℝ) = Real.log C := by field_simp [hn_pos.ne']
    push_cast at hdiv
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hlim_le : ((1 : ℝ) + 394 / 100000) / (2 * Real.exp 1) ≤ Real.log C :=
    le_of_tendsto hexp_lim hlogC
  exact exp_g0_target_gt.trans ((Real.exp_le_exp.mpr hlim_le).trans (Real.exp_log hC).le)

end ReverseBrunnMinkowskiLB
