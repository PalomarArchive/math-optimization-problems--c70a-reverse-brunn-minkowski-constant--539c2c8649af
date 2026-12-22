module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.TransferCert


open scoped BigOperators Pointwise
open Real Finset Set MeasureTheory

public section

namespace ReverseBrunnMinkowskiLB

@[expose] def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)

@[expose] def crossPolytope (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∑ i : Fin n, |x i| ≤ 1}

theorem unitCube_isCompact (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem unitCube_convex (n : ℕ) : Convex ℝ (unitCube n) :=
  convex_pi (fun _ _ => convex_Icc (-1 : ℝ) 1)

theorem unitCube_symm (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ unitCube n) : -x ∈ unitCube n := by
  intro i _
  have hi : -1 ≤ x i ∧ x i ≤ 1 := hx i (Set.mem_univ i)
  exact ⟨by change -1 ≤ -x i; linarith [hi.2], by change -x i ≤ 1; linarith [hi.1]⟩

theorem unitCube_interior_nonempty (n : ℕ) : (interior (unitCube n)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1 : ℝ) 1), ?_, ?_, ?_⟩⟩
  · intro x hx i hi; exact Set.Ioo_subset_Icc_self (hx i hi)
  · exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  · intro i _; exact ⟨by norm_num, by norm_num⟩

theorem volume_unitCube (n : ℕ) :
    MeasureTheory.volume (unitCube n) = (2 : ENNReal) ^ n := by
  unfold unitCube
  rw [MeasureTheory.volume_pi_pi]
  have h : ∀ _ : Fin n, MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    intro _; rw [Real.volume_Icc]; norm_num
  simp [Real.volume_Icc]; norm_num

theorem crossPolytope_convex (n : ℕ) : Convex ℝ (crossPolytope n) := by
  intro x hx y hy a b ha hb hab
  have hx' : ∑ i : Fin n, |x i| ≤ 1 := hx
  have hy' : ∑ i : Fin n, |y i| ≤ 1 := hy
  show ∑ i : Fin n, |(a • x + b • y) i| ≤ 1
  calc ∑ i : Fin n, |a * x i + b * y i|
      ≤ ∑ i : Fin n, (a * |x i| + b * |y i|) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i : Fin n, |x i|) + b * (∑ i : Fin n, |y i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

theorem crossPolytope_symm (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ crossPolytope n) :
    -x ∈ crossPolytope n := by
  have hx' : ∑ i : Fin n, |x i| ≤ 1 := hx
  show ∑ i : Fin n, |-x i| ≤ 1
  simpa [abs_neg] using hx'

theorem crossPolytope_isCompact (n : ℕ) : IsCompact (crossPolytope n) := by
  refine IsCompact.of_isClosed_subset (unitCube_isCompact n) ?_ ?_
  · refine isClosed_le ?_ continuous_const
    have hcont : ∀ t : Finset (Fin n), Continuous (fun x : Fin n → ℝ => ∑ i ∈ t, |x i|) := by
      intro t; induction t using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t ha ih =>
        have hadd : Continuous (fun x : Fin n → ℝ => |x a| + ∑ i ∈ t, |x i|) :=
          (continuous_apply a).abs.add ih
        convert hadd using 1
        ext x; exact Finset.sum_cons ha
    exact hcont Finset.univ
  · intro x hx i _
    have hx' : ∑ j : Fin n, |x j| ≤ 1 := hx
    have hle : |x i| ≤ ∑ j : Fin n, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    exact abs_le.mp (hle.trans hx')

theorem crossPolytope_interior_nonempty (n : ℕ) : (interior (crossPolytope n)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨{x : Fin n → ℝ | ∑ i : Fin n, |x i| < 1}, ?_, ?_, ?_⟩⟩
  · intro x hx; have hx' : ∑ i : Fin n, |x i| < 1 := hx; exact le_of_lt hx'
  · refine isOpen_lt ?_ continuous_const
    have hcont : ∀ t : Finset (Fin n), Continuous (fun x : Fin n → ℝ => ∑ i ∈ t, |x i|) := by
      intro t; induction t using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t ha ih =>
        have hadd : Continuous (fun x : Fin n → ℝ => |x a| + ∑ i ∈ t, |x i|) :=
          (continuous_apply a).abs.add ih
        convert hadd using 1
        ext x; exact Finset.sum_cons ha
    exact hcont Finset.univ
  · show ∑ i : Fin n, |(0 : ℝ)| < 1; norm_num

theorem am_gm_sqrt_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hprod : 1 ≤ ∏ i ∈ s, g i) :
    (s.card : ℝ) ≤ ∑ i ∈ s, Real.sqrt (g i) := by
  have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ 1 / (s.card : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hc_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ))
    (fun i => Real.sqrt (g i)) hw_nn hw_sum (fun i _ => Real.sqrt_nonneg _)
  have hlhs : 1 ≤ ∏ i ∈ s, Real.sqrt (g i) ^ (1 / (s.card : ℝ)) := by
    have hprod_eq : ∀ t : Finset ι, ∏ i ∈ t, Real.sqrt (g i) ^ (1 / (s.card : ℝ)) =
        (∏ i ∈ t, Real.sqrt (g i)) ^ (1 / (s.card : ℝ)) := by
      intro t; induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
            ← Real.mul_rpow (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))]
    rw [hprod_eq s]
    have hsqrt_prod : 1 ≤ ∏ i ∈ s, Real.sqrt (g i) := by
      have hsq : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ g i) →
          ∏ i ∈ t, Real.sqrt (g i) = Real.sqrt (∏ i ∈ t, g i) := by
        intro t ht; induction t using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons,
              ih (fun i hi => ht i (Finset.mem_cons_of_mem hi)),
              ← Real.sqrt_mul (ht a (Finset.mem_cons_self a t))]
      rw [hsq s hg]
      exact Real.le_sqrt_of_sq_le (by linarith)
    exact Real.one_le_rpow hsqrt_prod (by positivity)
  have hrhs : ∑ i ∈ s, (1 / (s.card : ℝ)) * Real.sqrt (g i) =
      (∑ i ∈ s, Real.sqrt (g i)) / (s.card : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rw [hrhs] at hgm
  have := hlhs.trans hgm
  rwa [le_div_iff₀ hc_pos, one_mul] at this

theorem factorial_lower_exp (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  by_cases hn : n = 0
  · subst hn; norm_num
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hsingle := Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) hmem
    exact hsingle.trans hs
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hterm
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have he_pos : (0 : ℝ) < (Real.exp 1) ^ n := pow_pos (Real.exp_pos 1) n
  rw [div_pow, div_le_iff₀ he_pos]
  rw [div_le_iff₀ hf_pos] at hterm
  linarith

theorem binomial_peak_lb {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (1 : ℝ) / ((n : ℝ) + 1) ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  set t : ℝ := (k : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]; rw [div_le_one hn_pos]; exact_mod_cast hk
  have hterm_le : ∀ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) ≤
      (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hstep_up : ∀ m, m < k →
        (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m) ≤
        (n.choose (m + 1) : ℝ) * t ^ (m + 1) * (1 - t) ^ (n - (m + 1)) := by
      intro m hm
      have hmn : m < n := lt_of_lt_of_le hm hk
      have hch : (n.choose (m + 1) : ℝ) * (m + 1) = (n.choose m : ℝ) * (n - m) := by
        have h := Nat.choose_succ_right_eq n m
        have h' : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n.choose m : ℝ) * ((n : ℝ) - m) := by
          have := congrArg (fun x : ℕ => (x : ℝ)) h
          push_cast [Nat.cast_sub hmn.le] at this
          linarith
        exact h'
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hpow : (1 - t) ^ (n - m) = (1 - t) ^ (n - (m + 1)) * (1 - t) := by
        rw [← pow_succ]; congr 1; omega
      rw [pow_succ t m, hpow]
      have hcmp : ((m : ℝ) + 1) * (1 - t) ≤ ((n : ℝ) - m) * t := by
        dsimp only [t]
        have h1 : ((m : ℝ) + 1) * (1 - (k : ℝ) / n) = ((m + 1 : ℝ) * (n - k)) / n := by
          field_simp [hn_pos.ne']
        have h2 : ((n : ℝ) - m) * ((k : ℝ) / n) = ((n - m : ℝ) * k) / n := by
          field_simp [hn_pos.ne']
        rw [h1, h2]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hm' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
        have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
        nlinarith
      have hfac_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hnn : 0 ≤ (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcmp hnn
      have hlhs_eq : ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1))) * (((m : ℝ) + 1) * (1 - t)) =
          ((m : ℝ) + 1) * ((n.choose m : ℝ) * t ^ m * ((1 - t) ^ (n - (m + 1)) * (1 - t))) := by ring
      have hrhs_eq : ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1))) * (((n : ℝ) - m) * t) =
          ((m : ℝ) + 1) * ((n.choose (m + 1) : ℝ) * (t ^ m * t) * (1 - t) ^ (n - (m + 1))) := by
        have := hch
        calc ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1))) * (((n : ℝ) - m) * t)
            = ((n.choose m : ℝ) * ((n : ℝ) - m)) * (t ^ m * t) * (1 - t) ^ (n - (m + 1)) := by ring
          _ = ((n.choose (m + 1) : ℝ) * ((m : ℝ) + 1)) * (t ^ m * t) * (1 - t) ^ (n - (m + 1)) := by
              rw [← hch]
          _ = _ := by ring
      rw [hlhs_eq, hrhs_eq] at hmul
      exact le_of_mul_le_mul_left hmul hfac_pos
    have hstep_dn : ∀ m, k ≤ m → m < n →
        (n.choose (m + 1) : ℝ) * t ^ (m + 1) * (1 - t) ^ (n - (m + 1)) ≤
        (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m) := by
      intro m hkm hmn
      have hch : (n.choose (m + 1) : ℝ) * (m + 1) = (n.choose m : ℝ) * (n - m) := by
        have h := Nat.choose_succ_right_eq n m
        have := congrArg (fun x : ℕ => (x : ℝ)) h
        push_cast [Nat.cast_sub hmn.le] at this
        linarith
      have hpow : (1 - t) ^ (n - m) = (1 - t) ^ (n - (m + 1)) * (1 - t) := by
        rw [← pow_succ]; congr 1; omega
      rw [pow_succ t m, hpow]
      have hcmp : ((n : ℝ) - m) * t ≤ ((m : ℝ) + 1) * (1 - t) := by
        dsimp only [t]
        have h1 : ((m : ℝ) + 1) * (1 - (k : ℝ) / n) = ((m + 1 : ℝ) * (n - k)) / n := by
          field_simp [hn_pos.ne']
        have h2 : ((n : ℝ) - m) * ((k : ℝ) / n) = ((n - m : ℝ) * k) / n := by
          field_simp [hn_pos.ne']
        rw [h1, h2]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
        have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
        nlinarith
      have hfac_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hnn : 0 ≤ (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcmp hnn
      have hrhs_eq : ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1))) * (((m : ℝ) + 1) * (1 - t)) =
          ((m : ℝ) + 1) * ((n.choose m : ℝ) * t ^ m * ((1 - t) ^ (n - (m + 1)) * (1 - t))) := by ring
      have hlhs_eq : ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1))) * (((n : ℝ) - m) * t) =
          ((m : ℝ) + 1) * ((n.choose (m + 1) : ℝ) * (t ^ m * t) * (1 - t) ^ (n - (m + 1))) := by
        calc ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - (m + 1))) * (((n : ℝ) - m) * t)
            = ((n.choose m : ℝ) * ((n : ℝ) - m)) * (t ^ m * t) * (1 - t) ^ (n - (m + 1)) := by ring
          _ = ((n.choose (m + 1) : ℝ) * ((m : ℝ) + 1)) * (t ^ m * t) * (1 - t) ^ (n - (m + 1)) := by
              rw [← hch]
          _ = _ := by ring
      rw [hlhs_eq, hrhs_eq] at hmul
      exact le_of_mul_le_mul_left hmul hfac_pos
    rcases le_or_gt j k with hjk | hjk
    · have hup : ∀ d, j + d ≤ k →
          (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) ≤
          (n.choose (j + d) : ℝ) * t ^ (j + d) * (1 - t) ^ (n - (j + d)) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (Nat.le_of_succ_le hd)
          have h2 := hstep_up (j + d) (by omega)
          have heq : j + (d + 1) = (j + d) + 1 := by omega
          rw [heq]; exact h1.trans h2
      have hspec := hup (k - j) (by omega)
      have heq : j + (k - j) = k := by omega
      rwa [heq] at hspec
    · have hdn : ∀ d, k + d ≤ j → j ≤ n →
          (n.choose (k + d) : ℝ) * t ^ (k + d) * (1 - t) ^ (n - (k + d)) ≤
          (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) := by
        intro d; induction d with
        | zero => intro _ _; simp
        | succ d ih =>
          intro hd hjn'
          have h1 := hstep_dn (k + d) (by omega) (by omega)
          have h2 := ih (Nat.le_of_succ_le hd) hjn'
          have heq : k + (d + 1) = (k + d) + 1 := by omega
          rw [heq]; exact h1.trans h2
      have hspec := hdn (j - k) (by omega) hjn
      have heq : k + (j - k) = j := by omega
      rwa [heq] at hspec
  have hsum : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) = 1 := by
    have h := add_pow t (1 - t) n
    have h1 : t + (1 - t) = 1 := by ring
    rw [h1, one_pow] at h
    calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)
        = ∑ m ∈ Finset.range (n + 1), t ^ m * (1 - t) ^ (n - m) * (n.choose m : ℝ) :=
          Finset.sum_congr rfl (fun j _ => by ring)
      _ = 1 := h.symm
  have hle_sum : 1 ≤ ((n : ℝ) + 1) * ((n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k)) := by
    calc (1 : ℝ)
        = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), ((n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k)) :=
          Finset.sum_le_sum hterm_le
      _ = ((n : ℝ) + 1) * ((n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rwa [div_le_iff₀ (by positivity), mul_comm]

end ReverseBrunnMinkowskiLB
