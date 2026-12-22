module

public import ReverseBrunnMinkowskiLB.TransferCert
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.BallBarthe


open scoped BigOperators
open Real Set Finset

public section

namespace ReverseBrunnMinkowskiLB

theorem hasDerivAt_phi0 {c : ℝ} (hc : 0 < c) :
    HasDerivAt phi0 ((c - Real.exp (-1)) / c ^ 2) c := by
  unfold phi0
  have h1 : HasDerivAt Real.log c⁻¹ c := Real.hasDerivAt_log hc.ne'
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-1) / x) (-(Real.exp (-1) / c ^ 2)) c := by
    have := (hasDerivAt_inv hc.ne').const_mul (Real.exp (-1))
    refine this.congr_deriv ?_; ring
  refine (h1.add h2).congr_deriv ?_
  field_simp [hc.ne']; ring

theorem phi0_antitoneOn : AntitoneOn phi0 (Ioc (0 : ℝ) (Real.exp (-1))) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun c => (c - Real.exp (-1)) / c ^ 2)
    (convex_Ioc 0 (Real.exp (-1))) ?_ ?_ ?_
  · exact fun c hc => (hasDerivAt_phi0 hc.1).continuousAt.continuousWithinAt
  · intro c hc
    have hc_pos : 0 < c := (interior_subset hc).1
    exact (hasDerivAt_phi0 hc_pos).hasDerivWithinAt
  · intro c hc
    have hmem := interior_subset hc
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmem.2) (sq_nonneg c)

theorem phi0_monotoneOn : MonotoneOn phi0 (Ici (Real.exp (-1))) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun c => (c - Real.exp (-1)) / c ^ 2)
    (convex_Ici (Real.exp (-1))) ?_ ?_ ?_
  · exact fun c hc => (hasDerivAt_phi0 (lt_of_lt_of_le (Real.exp_pos (-1)) hc)).continuousAt.continuousWithinAt
  · intro c hc
    have hc_pos : 0 < c := lt_of_lt_of_le (Real.exp_pos (-1)) (interior_subset hc)
    exact (hasDerivAt_phi0 hc_pos).hasDerivWithinAt
  · intro c hc
    have hmem := interior_subset hc
    exact div_nonneg (sub_nonneg.mpr hmem) (sq_nonneg c)

theorem phi0_min_on_Icc {a b c : ℝ} (ha : 0 < a) (hc : c ∈ Icc a b) :
    (if a ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ b then (0 : ℝ) else min (phi0 a) (phi0 b)) ≤
      phi0 c := by
  split_ifs with h
  · exact phi0_nonneg (lt_of_lt_of_le ha hc.1)
  · rcases le_or_gt c (Real.exp (-1)) with hle | hgt
    · have hb_le : b ≤ Real.exp (-1) := by
        by_contra hnb; push Not at hnb
        exact h ⟨by linarith [hc.1], hnb.le⟩
      have hmin := phi0_antitoneOn ⟨lt_of_lt_of_le ha hc.1, hle⟩ ⟨lt_of_lt_of_le ha (hc.1.trans hc.2), hb_le⟩ hc.2
      exact (min_le_right _ _).trans hmin
    · have ha_ge : Real.exp (-1) ≤ a := by
        by_contra hna; push Not at hna
        exact h ⟨hna.le, by linarith [hc.2]⟩
      have hmin := phi0_monotoneOn ha_ge (ha_ge.trans hc.1) hc.1
      exact (min_le_left _ _).trans hmin

theorem outside_core_nonneg {c μ τ q : ℝ} (hc : 0 ≤ c) (hphi : μ + τ ≤ phi0 c) (hq : 0 ≤ q) :
    0 ≤ c * (phi0 c - μ - τ + q) :=
  mul_nonneg hc (by linarith)

theorem entropy_deficit_identity {n : ℕ} (hn : 1 ≤ n)
    (c q : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    {k μ D : ℝ} (hk : ∑ i : Fin n, c i = k)
    (hcomp : 0 ≤ ∑ i : Fin n, c i * (phi0 (c i) - μ + q i))
    (hD : ∑ i : Fin n, c i * q i ≤ 2 * D) :
    let t := k / (n : ℝ)
    (n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + μ / 2 * t) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n, c i * Real.log (c i)) - k * Real.log t + D := by
  intro t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_phi0 : ∑ i : Fin n, c i * phi0 (c i) =
      (∑ i : Fin n, c i * Real.log (c i)) + (n : ℝ) * Real.exp (-1) := by
    have hterm : ∀ i : Fin n, c i * phi0 (c i) = c i * Real.log (c i) + Real.exp (-1) := by
      intro i; unfold phi0; rw [mul_add, mul_div_cancel₀ _ (hc i).ne']
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hcomp_exp : ∑ i : Fin n, c i * (phi0 (c i) - μ + q i) =
      (∑ i : Fin n, c i * Real.log (c i)) + (n : ℝ) * Real.exp (-1) - μ * k +
        ∑ i : Fin n, c i * q i := by
    have hterm : ∀ i : Fin n, c i * (phi0 (c i) - μ + q i) =
        c i * phi0 (c i) - μ * c i + c i * q i := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_phi0, hk]
  rw [hcomp_exp] at hcomp
  have hexp_inv : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have ht_mul : (n : ℝ) * t = k := by dsimp only [t]; field_simp [hn_pos.ne']
  rw [hexp_inv] at hcomp
  have hdiv : (n : ℝ) * (1 / (2 * Real.exp 1)) = (1 / 2) * ((n : ℝ) * (1 / Real.exp 1)) := by ring
  have hgoal_eq : (n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + μ / 2 * t) =
      -k * Real.log t - (1 / 2) * ((n : ℝ) * (1 / Real.exp 1)) + (1 / 2) * (μ * k) := by
    calc (n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + μ / 2 * t)
        = -((n : ℝ) * t) * Real.log t - (n : ℝ) * (1 / (2 * Real.exp 1)) +
            (1 / 2) * (μ * ((n : ℝ) * t)) := by ring
      _ = _ := by rw [ht_mul, hdiv]
  rw [hgoal_eq]
  linarith

theorem entropy_deficit_identity_v2 {n : ℕ} (hn : 1 ≤ n)
    (c q : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    {k μ D : ℝ} (hk : ∑ i : Fin n, c i = k)
    (hcomp : 0 ≤ ∑ i : Fin n, c i * (phi0 (c i) - μ + q i))
    (hD : ∑ i : Fin n, c i * q i ≤ 2 * D) :
    let t := k / (n : ℝ)
    (n : ℝ) * (-1 / (2 * Real.exp 1) + μ / 2 * t) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n, c i * Real.log (c i)) + D := by
  intro t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_phi0 : ∑ i : Fin n, c i * phi0 (c i) =
      (∑ i : Fin n, c i * Real.log (c i)) + (n : ℝ) * Real.exp (-1) := by
    have hterm : ∀ i : Fin n, c i * phi0 (c i) = c i * Real.log (c i) + Real.exp (-1) := by
      intro i; unfold phi0; rw [mul_add, mul_div_cancel₀ _ (hc i).ne']
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hcomp_exp : ∑ i : Fin n, c i * (phi0 (c i) - μ + q i) =
      (∑ i : Fin n, c i * Real.log (c i)) + (n : ℝ) * Real.exp (-1) - μ * k +
        ∑ i : Fin n, c i * q i := by
    have hterm : ∀ i : Fin n, c i * (phi0 (c i) - μ + q i) =
        c i * phi0 (c i) - μ * c i + c i * q i := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_phi0, hk]
  rw [hcomp_exp, Real.exp_neg, ← one_div] at hcomp
  have ht_mul : (n : ℝ) * t = k := by dsimp only [t]; field_simp [hn_pos.ne']
  have hgoal_eq : (n : ℝ) * (-1 / (2 * Real.exp 1) + μ / 2 * t) =
      -(1 / 2) * ((n : ℝ) * (1 / Real.exp 1)) + (1 / 2) * (μ * k) := by
    calc (n : ℝ) * (-1 / (2 * Real.exp 1) + μ / 2 * t)
        = -(1 / 2) * ((n : ℝ) * (1 / Real.exp 1)) + (1 / 2) * (μ * ((n : ℝ) * t)) := by ring
      _ = -(1 / 2) * ((n : ℝ) * (1 / Real.exp 1)) + (1 / 2) * (μ * k) := by rw [ht_mul]
  rw [hgoal_eq]
  linarith

end ReverseBrunnMinkowskiLB
