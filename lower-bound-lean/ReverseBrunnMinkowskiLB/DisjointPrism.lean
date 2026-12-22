module

public import ReverseBrunnMinkowskiLB.ZonotopeReduction
public import ReverseBrunnMinkowskiLB.SzaszAMGM
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity


open scoped BigOperators Matrix
open Real Matrix Finset

public section

namespace ReverseBrunnMinkowskiLB

theorem prism_to_asymptotic_step {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    {C : ℝ} (_hC : 0 < C) {U : Matrix (Fin n) (Fin n) ℝ} (hdet : |U.det| = 1)
    {volSum : ℝ} (hvol_le : volSum ≤ C ^ n)
    (hprism :
      let t := (k : ℝ) / (n : ℝ)
      let a := t * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2
      let b := (1 - t) / 2
      a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
          Real.sqrt (minorDet (Uᵀ * U) S)) ≤
        volSum) :
    let t := (k : ℝ) / (n : ℝ)
    (1 / ((n : ℝ) + 1)) *
      Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) ≤
      C ^ n := by
  intro t
  set a : ℝ := t * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2
  set b : ℝ := (1 - t) / 2
  set E : ℝ := Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr hk1) hn_pos
  have ht_lt1 : t < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hnf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hkf_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsz := gram_sum_sqrt_minorDet_ge_choose (by omega : 1 ≤ n - k) (by omega : n - k ≤ n) hdet
  rw [Nat.choose_symm hkn.le] at hsz
  have hpow_a : a ^ k * (2 : ℝ) ^ k = t ^ k * ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k := by
    rw [← mul_pow]; dsimp only [a]; ring
  have h2b : 2 * b = 1 - t := by dsimp only [b]; ring
  have hfact_mono : (k.factorial : ℝ) ^ n ≤ (n.factorial : ℝ) ^ k := by
    have hstep1 : (k.factorial : ℝ) ^ (n - k) ≤ ((k : ℝ) ^ k) ^ (n - k) := by
      gcongr
      exact_mod_cast Nat.factorial_le_pow k
    have hprod_eq : (n.factorial : ℝ) = (k.factorial : ℝ) * ∏ j ∈ Finset.range (n - k), ((k + 1 + j : ℕ) : ℝ) := by
      have hnat : ∀ d : ℕ, (k + d).factorial = k.factorial * ∏ j ∈ Finset.range d, (k + 1 + j) := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
          rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ, Finset.prod_range_succ, ih]
          ring
      have := hnat (n - k)
      rw [show k + (n - k) = n by omega] at this
      exact_mod_cast this
    have hstep2 : (k : ℝ) ^ (n - k) ≤ ∏ j ∈ Finset.range (n - k), ((k + 1 + j : ℕ) : ℝ) := by
      calc (k : ℝ) ^ (n - k)
          = ∏ _j ∈ Finset.range (n - k), (k : ℝ) := by simp
        _ ≤ ∏ j ∈ Finset.range (n - k), ((k + 1 + j : ℕ) : ℝ) := by
            have hgen : ∀ d : ℕ, ∏ _j ∈ Finset.range d, (k : ℝ) ≤
                ∏ j ∈ Finset.range d, ((k + 1 + j : ℕ) : ℝ) := by
              intro d; induction d with
              | zero => simp
              | succ d ih =>
                rw [Finset.prod_range_succ, Finset.prod_range_succ]
                exact mul_le_mul ih (by exact_mod_cast (by omega : k ≤ k + 1 + d))
                  (by positivity) (by positivity)
            exact hgen (n - k)
    have hsplit_n : (k.factorial : ℝ) ^ n = (k.factorial : ℝ) ^ k * (k.factorial : ℝ) ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    have hsplit_r : (n.factorial : ℝ) ^ k =
        (k.factorial : ℝ) ^ k * (∏ j ∈ Finset.range (n - k), ((k + 1 + j : ℕ) : ℝ)) ^ k := by
      rw [hprod_eq, mul_pow]
    rw [hsplit_n, hsplit_r]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hkf_pos.le k)
    calc (k.factorial : ℝ) ^ (n - k)
        ≤ ((k : ℝ) ^ k) ^ (n - k) := hstep1
      _ = ((k : ℝ) ^ (n - k)) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (∏ j ∈ Finset.range (n - k), ((k + 1 + j : ℕ) : ℝ)) ^ k := by
          exact pow_le_pow_left₀ (by positivity) hstep2 k
  have hfact_ratio : 1 ≤ ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hkf_pos, one_mul]
    have hpow : (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k) ^ n = (n.factorial : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((n.factorial : ℝ) ^ (1 / (n : ℝ))) k,
          ← Real.rpow_mul hnf_pos.le, ← Real.rpow_natCast _ n,
          ← Real.rpow_mul hnf_pos.le]
      have : (1 / (n : ℝ)) * (k : ℝ) * (n : ℝ) = (k : ℝ) := by field_simp [hn_pos.ne']
      rw [this, Real.rpow_natCast]
    have hr_nn : 0 ≤ ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k := by positivity
    by_contra hlt; push Not at hlt
    have : (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k) ^ n < (k.factorial : ℝ) ^ n :=
      pow_lt_pow_left₀ hlt hr_nn (by omega)
    linarith [hpow, hfact_mono]
  have hbin : (1 : ℝ) / ((n : ℝ) + 1) ≤ (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) :=
    binomial_peak_lb hn hkn.le
  have hE_pos : 0 < E := Real.exp_pos _
  have hstep_comb :
      (1 / ((n : ℝ) + 1)) * E ≤
      a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) * E *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
          Real.sqrt (minorDet (Uᵀ * U) S)) := by
    have hcoeff_eq : a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) =
        t ^ k * (1 - t) ^ (n - k) * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ)) := by
      rw [h2b]
      have : a ^ k * (1 - t) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) =
          (a ^ k * (2 : ℝ) ^ k) * (1 - t) ^ (n - k) / (k.factorial : ℝ) := by ring
      rw [this, hpow_a]; ring
    rw [hcoeff_eq]
    have hprod_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤
        t ^ k * (1 - t) ^ (n - k) * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ)) *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
            Real.sqrt (minorDet (Uᵀ * U) S)) := by
      have h1 : t ^ k * (1 - t) ^ (n - k) * 1 ≤
          t ^ k * (1 - t) ^ (n - k) * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfact_ratio (mul_nonneg (pow_nonneg ht_pos.le k) (pow_nonneg (sub_nonneg.mpr ht_lt1.le) _))
      have h2 := mul_le_mul h1 hsz (by positivity)
        (mul_nonneg (mul_nonneg (pow_nonneg ht_pos.le k) (pow_nonneg (sub_nonneg.mpr ht_lt1.le) _)) (by linarith))
      calc (1 : ℝ) / ((n : ℝ) + 1)
          ≤ (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) := hbin
        _ = t ^ k * (1 - t) ^ (n - k) * 1 * (n.choose k : ℝ) := by ring
        _ ≤ _ := h2
    calc (1 / ((n : ℝ) + 1)) * E
        ≤ (t ^ k * (1 - t) ^ (n - k) * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ)) *
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
              Real.sqrt (minorDet (Uᵀ * U) S))) * E :=
          mul_le_mul_of_nonneg_right hprod_ge hE_pos.le
      _ = _ := by ring
  exact hstep_comb.trans (hprism.trans hvol_le)

theorem factorial_upper_exp {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      field_simp [he_pos.ne']; exact le_rfl
    | succ r =>
      set m : ℕ := r + 1
      have hm1 : 1 ≤ m := Nat.succ_pos r
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hih := ih hm1
      have hpow_ge_e : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
        have hpos_frac : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
        have hlog : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hpos_frac
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        have hlog_inv : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [show ((m + 1 : ℕ) : ℝ) / (m : ℝ) = ((m : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ by rw [inv_div],
              Real.log_inv]
          linarith
        have hmul_log : 1 ≤ ((m + 1 : ℕ) : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog_inv hm1_pos.le
          have hcancel : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 :=
            mul_one_div_cancel hm1_pos.ne'
          linarith
        have hexp := Real.exp_le_exp.mpr hmul_log
        rwa [← Real.log_pow, Real.exp_log (pow_pos (div_pos hm1_pos hm_pos) (m + 1))] at hexp
      have hratio : Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤
          Real.exp 1 * ((m : ℝ) / Real.exp 1) ^ m *
            (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) * ((m : ℝ) / Real.exp 1) := by
        have hrew : ((m : ℝ) / Real.exp 1) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) =
            (m : ℝ) * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) / Real.exp 1) := by ring
        have hge1 : 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) / Real.exp 1 :=
          (one_le_div he_pos).mpr hpow_ge_e
        calc Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m
            = Real.exp 1 * ((m : ℝ) / Real.exp 1) ^ m * ((m : ℝ) * 1) := by ring
          _ ≤ Real.exp 1 * ((m : ℝ) / Real.exp 1) ^ m *
                ((m : ℝ) * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) / Real.exp 1)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge1 hm_pos.le) (by positivity)
          _ = _ := by rw [← hrew]; ring
      have hsimp : ((m : ℝ) / Real.exp 1) ^ m * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) *
          ((m : ℝ) / Real.exp 1) = (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        rw [show ((m : ℝ) / Real.exp 1) ^ m * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) *
            ((m : ℝ) / Real.exp 1) =
            ((m : ℝ) / Real.exp 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) by ring]
        rw [← mul_pow]; congr 1; field_simp [hm_pos.ne']
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
          ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
            mul_le_mul_of_nonneg_left hih hm1_pos.le
        _ ≤ ((m + 1 : ℕ) : ℝ) *
              (Real.exp 1 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hm1_pos.le
            calc Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m
                ≤ Real.exp 1 * ((m : ℝ) / Real.exp 1) ^ m *
                    (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) * ((m : ℝ) / Real.exp 1) := hratio
              _ = Real.exp 1 * (((m : ℝ) / Real.exp 1) ^ m *
                    (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) * ((m : ℝ) / Real.exp 1)) := by ring
              _ = Real.exp 1 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by rw [hsimp]
        _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by ring

theorem prism_to_asymptotic_exact {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    {C : ℝ} (_hC : 0 < C) {U : Matrix (Fin n) (Fin n) ℝ} (hdet : |U.det| = 1)
    {volSum : ℝ} (hvol_le : volSum ≤ C ^ n)
    (hprism :
      let t := (k : ℝ) / (n : ℝ)
      let a := t * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2
      let b := (1 - t) / 2
      a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
          Real.sqrt (minorDet (Uᵀ * U) S)) ≤
        volSum) :
    let t := (k : ℝ) / (n : ℝ)
    (1 / (Real.exp 1 * (n : ℝ) * ((n : ℝ) + 1))) *
      Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) ≤
      C ^ n := by
  intro t
  set a : ℝ := t * (n.factorial : ℝ) ^ (1 / (n : ℝ)) / 2
  set b : ℝ := (1 - t) / 2
  set E0 : ℝ := Real.exp ((n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have ht_pos : 0 < t := div_pos hk_pos hn_pos
  have ht_lt1 : t < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hnf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hkf_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hsz := gram_sum_sqrt_minorDet_ge_choose (by omega : 1 ≤ n - k) (by omega : n - k ≤ n) hdet
  rw [Nat.choose_symm hkn.le] at hsz
  have hpow_a : a ^ k * (2 : ℝ) ^ k = t ^ k * ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k := by
    rw [← mul_pow]; dsimp only [a]; ring
  have h2b : 2 * b = 1 - t := by dsimp only [b]; ring
  have hnf_lb : ((n : ℝ) / Real.exp 1) ^ k ≤ ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k := by
    have h1 := factorial_lower_exp n
    have h2 : (n : ℝ) / Real.exp 1 ≤ (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hn_pos]
      rw [Real.rpow_natCast, ← Real.rpow_mul hnf_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      exact h1
    exact pow_le_pow_left₀ (by positivity) h2 k
  have hkf_ub : (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k :=
    factorial_upper_exp hk1
  have hfact_ratio :
      (1 / (Real.exp 1 * (n : ℝ))) * Real.exp (-(k : ℝ) * Real.log t) ≤
        ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ) := by
    have hexp_t : Real.exp (-(k : ℝ) * Real.log t) = ((n : ℝ) / (k : ℝ)) ^ k := by
      rw [show -(k : ℝ) * Real.log t = Real.log t⁻¹ * (k : ℝ) by rw [Real.log_inv]; ring]
      rw [Real.exp_mul, Real.exp_log (inv_pos.mpr ht_pos), Real.rpow_natCast]
      congr 1; dsimp only [t]; field_simp [hk_pos.ne', hn_pos.ne']
    rw [hexp_t]
    have hratio : ((n : ℝ) / Real.exp 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k = ((n : ℝ) / (k : ℝ)) ^ k := by
      rw [← div_pow]; congr 1; field_simp [he_pos.ne', hk_pos.ne']
    calc (1 / (Real.exp 1 * (n : ℝ))) * ((n : ℝ) / (k : ℝ)) ^ k
        ≤ (1 / (Real.exp 1 * (k : ℝ))) * ((n : ℝ) / (k : ℝ)) ^ k := by
          gcongr
      _ = ((n : ℝ) / Real.exp 1) ^ k / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
          rw [← hratio]; ring
      _ ≤ ((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ) :=
          div_le_div₀ (by positivity) hnf_lb hkf_pos hkf_ub
  have hbin : (1 : ℝ) / ((n : ℝ) + 1) ≤ (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) :=
    binomial_peak_lb hn hkn.le
  have hE_split :
      Real.exp ((n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)) =
        Real.exp (-(k : ℝ) * Real.log t) * E0 := by
    dsimp only [E0]; rw [← Real.exp_add]; congr 1
    have ht_mul : (n : ℝ) * t = (k : ℝ) := by dsimp only [t]; field_simp [hn_pos.ne']
    calc (n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t)
        = -((n : ℝ) * t) * Real.log t + (n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t) := by ring
      _ = -(k : ℝ) * Real.log t + (n : ℝ) * (-1 / (2 * Real.exp 1) + (394 / 100000) / 2 * t) := by rw [ht_mul]
  rw [hE_split]
  have hcoeff_eq : a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) =
      t ^ k * (1 - t) ^ (n - k) * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ)) := by
    rw [h2b]
    have : a ^ k * (1 - t) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) =
        (a ^ k * (2 : ℝ) ^ k) * (1 - t) ^ (n - k) / (k.factorial : ℝ) := by ring
    rw [this, hpow_a]; ring
  have hcomb : (1 / (Real.exp 1 * (n : ℝ) * ((n : ℝ) + 1))) * (Real.exp (-(k : ℝ) * Real.log t) * E0) ≤
      a ^ k * (2 * b) ^ (n - k) * ((2 : ℝ) ^ k / (k.factorial : ℝ)) * E0 *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
          Real.sqrt (minorDet (Uᵀ * U) S)) := by
    rw [hcoeff_eq]
    have ht_nn : 0 ≤ t ^ k * (1 - t) ^ (n - k) :=
      mul_nonneg (pow_nonneg ht_pos.le k) (pow_nonneg (sub_nonneg.mpr ht_lt1.le) _)
    have h1 := mul_le_mul_of_nonneg_left hfact_ratio ht_nn
    have h2 := mul_le_mul h1 hsz (by positivity)
      (mul_nonneg ht_nn (div_nonneg (by positivity) hkf_pos.le))
    have h3 : (1 / ((n : ℝ) + 1)) * ((1 / (Real.exp 1 * (n : ℝ))) * Real.exp (-(k : ℝ) * Real.log t)) ≤
        t ^ k * (1 - t) ^ (n - k) * (((n.factorial : ℝ) ^ (1 / (n : ℝ))) ^ k / (k.factorial : ℝ)) *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
            Real.sqrt (minorDet (Uᵀ * U) S)) := by
      calc (1 / ((n : ℝ) + 1)) * ((1 / (Real.exp 1 * (n : ℝ))) * Real.exp (-(k : ℝ) * Real.log t))
          ≤ ((n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k)) *
              ((1 / (Real.exp 1 * (n : ℝ))) * Real.exp (-(k : ℝ) * Real.log t)) :=
            mul_le_mul_of_nonneg_right hbin (by positivity)
        _ = t ^ k * (1 - t) ^ (n - k) *
              ((1 / (Real.exp 1 * (n : ℝ))) * Real.exp (-(k : ℝ) * Real.log t)) * (n.choose k : ℝ) := by ring
        _ ≤ _ := h2
    calc (1 / (Real.exp 1 * (n : ℝ) * ((n : ℝ) + 1))) * (Real.exp (-(k : ℝ) * Real.log t) * E0)
        = ((1 / ((n : ℝ) + 1)) * ((1 / (Real.exp 1 * (n : ℝ))) * Real.exp (-(k : ℝ) * Real.log t))) * E0 := by
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [he_pos.ne', hn_pos.ne', hn1]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by ring
  exact hcomb.trans (hprism.trans hvol_le)

end ReverseBrunnMinkowskiLB
