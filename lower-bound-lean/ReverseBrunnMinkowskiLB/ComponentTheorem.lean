module

public import ReverseBrunnMinkowskiLB.ComponentSoundness
public import ReverseBrunnMinkowskiLB.TransferCert
public import ReverseBrunnMinkowskiLB.ContinuousCertBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.DisjointPrismGeom


open scoped BigOperators
open Real Finset Set

public section

namespace ReverseBrunnMinkowskiLB

theorem phi0_left_bcore_ge :
    (394 : ℝ) / 100000 + (2010 : ℝ) / 100000 / (3 / 4) ≤ phi0 ((289 : ℝ) / 1000) := by
  unfold phi0
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hterm2 : (1000 : ℝ) / (289 * 2.7182818286) ≤ Real.exp (-1) / ((289 : ℝ) / 1000) := by
    rw [Real.exp_neg]
    have heq : (Real.exp 1)⁻¹ / ((289 : ℝ) / 1000) = 1000 / (289 * Real.exp 1) := by
      field_simp [he_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hterm1 : -(12414 : ℝ) / 10000 ≤ Real.log ((289 : ℝ) / 1000) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 289 / 1000)]
    set y : ℝ := (12414 : ℝ) / 10000
    have hy_sum : (∑ k ∈ Finset.range 10, y ^ k / (k.factorial : ℝ)) ≤ Real.exp y :=
      Real.sum_le_exp_of_nonneg (by dsimp only [y]; norm_num) 10
    have hy_lb : (1000 : ℝ) / 289 ≤ ∑ k ∈ Finset.range 10, y ^ k / (k.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [y]; norm_num [Nat.factorial]
    have hexp_ge : (1000 : ℝ) / 289 ≤ Real.exp y := hy_lb.trans hy_sum
    have hneg : Real.exp (-(12414 : ℝ) / 10000) = (Real.exp y)⁻¹ := by
      dsimp only [y]; rw [neg_div, Real.exp_neg]
    rw [hneg]
    calc (Real.exp y)⁻¹ ≤ ((1000 : ℝ) / 289)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ = 289 / 1000 := by norm_num
  have hnum : (394 : ℝ) / 100000 + (2010 : ℝ) / 100000 / (3 / 4) ≤
      -(12414 : ℝ) / 10000 + 1000 / (289 * 2.7182818286) := by norm_num
  linarith

theorem phi0_right_bcore_ge :
    (394 : ℝ) / 100000 + (2010 : ℝ) / 100000 / (3 / 4) ≤ phi0 ((478 : ℝ) / 1000) := by
  unfold phi0
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hterm2 : (1000 : ℝ) / (478 * 2.7182818286) ≤ Real.exp (-1) / ((478 : ℝ) / 1000) := by
    rw [Real.exp_neg]
    have heq : (Real.exp 1)⁻¹ / ((478 : ℝ) / 1000) = 1000 / (478 * Real.exp 1) := by
      field_simp [he_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hterm1 : -(7385 : ℝ) / 10000 ≤ Real.log ((478 : ℝ) / 1000) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 478 / 1000)]
    set y : ℝ := (7385 : ℝ) / 10000
    have hy_sum : (∑ k ∈ Finset.range 9, y ^ k / (k.factorial : ℝ)) ≤ Real.exp y :=
      Real.sum_le_exp_of_nonneg (by dsimp only [y]; norm_num) 9
    have hy_lb : (1000 : ℝ) / 478 ≤ ∑ k ∈ Finset.range 9, y ^ k / (k.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp only [y]; norm_num [Nat.factorial]
    have hexp_ge : (1000 : ℝ) / 478 ≤ Real.exp y := hy_lb.trans hy_sum
    have hneg : Real.exp (-(7385 : ℝ) / 10000) = (Real.exp y)⁻¹ := by
      dsimp only [y]; rw [neg_div, Real.exp_neg]
    rw [hneg]
    calc (Real.exp y)⁻¹ ≤ ((1000 : ℝ) / 478)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ = 478 / 1000 := by norm_num
  have hnum : (394 : ℝ) / 100000 + (2010 : ℝ) / 100000 / (3 / 4) ≤
      -(7385 : ℝ) / 10000 + 1000 / (478 * 2.7182818286) := by norm_num
  linarith

theorem bcore_phi0_ge_req {c : ℝ} (hc : 0 < c)
    (hout : c < (289 : ℝ) / 1000 ∨ (478 : ℝ) / 1000 < c) :
    (394 : ℝ) / 100000 + (2010 : ℝ) / 100000 / (3 / 4) ≤ phi0 c := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rcases hout with hlo | hhi
  · have h289_le : (289 : ℝ) / 1000 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) he_pos]; linarith
    have hanti := phi0_antitoneOn ⟨hc, hlo.le.trans h289_le⟩ ⟨by norm_num, h289_le⟩ hlo.le
    exact phi0_left_bcore_ge.trans hanti
  · have h478_ge : Real.exp (-1) ≤ (478 : ℝ) / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ he_pos (by norm_num)]; linarith
    have hmono := phi0_monotoneOn h478_ge (h478_ge.trans hhi.le) hhi.le
    exact phi0_right_bcore_ge.trans hmono

theorem component_deficit_nonneg {n : ℕ}
    (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i)
    (c q r : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) {μ : ℝ}
    (hnode : ∀ i : Fin n,
      0 ≤ phi0 (c i) - μ + q i + ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0)) :
    0 ≤ ∑ i : Fin n, c i * (phi0 (c i) - μ + q i) := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, c i *
      (phi0 (c i) - μ + q i + ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0)) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (hnode i))
  have hsplit : ∑ i : Fin n, c i *
      (phi0 (c i) - μ + q i + ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0)) =
      (∑ i : Fin n, c i * (phi0 (c i) - μ + q i)) +
      (∑ i : Fin n, ∑ j : Fin n, (if adj i j then c i * c j * (r j - r i) else 0)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
  rw [hsplit, component_transfer_cancel adj hsym c r, add_zero] at hsum_nn
  exact hsum_nn

theorem frame_entropy_from_component {n : ℕ} (hn : 1 ≤ n)
    (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i)
    (c q r : Fin n → ℝ) (hc : ∀ i, 0 < c i) {k μ D : ℝ}
    (hk : ∑ i : Fin n, c i = k)
    (hD : ∑ i : Fin n, c i * q i ≤ 2 * D)
    (hnode : ∀ i : Fin n,
      0 ≤ phi0 (c i) - μ + q i + ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0)) :
    let t := k / (n : ℝ)
    (n : ℝ) * (-t * Real.log t - 1 / (2 * Real.exp 1) + μ / 2 * t) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n, c i * Real.log (c i)) - k * Real.log t + D :=
  entropy_deficit_identity hn c q hc hk
    (component_deficit_nonneg adj hsym c q r (fun i => (hc i).le) hnode) hD

theorem frame_entropy_from_component_v2 {n : ℕ} (hn : 1 ≤ n)
    (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i)
    (c q r : Fin n → ℝ) (hc : ∀ i, 0 < c i) {k μ D : ℝ}
    (hk : ∑ i : Fin n, c i = k)
    (hD : ∑ i : Fin n, c i * q i ≤ 2 * D)
    (hnode : ∀ i : Fin n,
      0 ≤ phi0 (c i) - μ + q i + ∑ j : Fin n, (if adj i j then c j * (r j - r i) else 0)) :
    let t := k / (n : ℝ)
    (n : ℝ) * (-1 / (2 * Real.exp 1) + μ / 2 * t) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n, c i * Real.log (c i)) + D :=
  entropy_deficit_identity_v2 hn c q hc hk
    (component_deficit_nonneg adj hsym c q r (fun i => (hc i).le) hnode) hD

end ReverseBrunnMinkowskiLB
