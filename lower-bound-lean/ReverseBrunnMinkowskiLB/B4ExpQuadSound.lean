module

public import ReverseBrunnMinkowskiLB.B4GridData
public import ReverseBrunnMinkowskiLB.ContinuousCertBridge
public import ReverseBrunnMinkowskiLB.ScalarC2pt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum


open scoped BigOperators
open Real MeasureTheory Set Finset

public section

namespace ReverseBrunnMinkowskiLB


lemma b4GSc_pos : (0 : ℝ) < (b4GSc : ℝ) := by norm_num [b4GSc]
lemma b4PSc_pos : (0 : ℝ) < (b4PSc : ℝ) := by norm_num [b4PSc]
lemma b4PDiv_pos : (0 : ℝ) < (b4PDiv : ℝ) := by norm_num [b4PDiv]

theorem b4Fdiv_le (a b : Int) (hb : 0 < b) : (b4Fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : b4Fdiv a b * b ≤ a := by
    unfold b4Fdiv
    have hadd := Int.fdiv_mul_add_fmod a b
    have hnn := Int.fmod_nonneg_of_pos a hb
    omega
  exact_mod_cast h1

theorem le_b4Cdiv (a b : Int) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (b4Cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ b4Cdiv a b * b := by
    unfold b4Cdiv
    have hadd := Int.fdiv_mul_add_fmod (-a) b
    have hnn := Int.fmod_nonneg_of_pos (-a) hb
    have hneg : -(Int.fdiv (-a) b) * b = -((Int.fdiv (-a) b) * b) := neg_mul _ _
    omega
  exact_mod_cast h1

lemma int_le_two_mul_fdiv_add_one (n : Int) : n ≤ 2 * b4Fdiv (n + 1) 2 := by
  unfold b4Fdiv
  have hadd := Int.fdiv_mul_add_fmod (n + 1) 2
  have hlt := Int.fmod_lt_of_pos (n + 1) (by decide : (0 : Int) < 2)
  omega

lemma nat_div_le_real (a b : Nat) (hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : a / b * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast h1

lemma real_le_nat_cdiv (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hmod
    omega
  exact_mod_cast h1

theorem b4MulIvLo_sound (x pL pH : Int) {p : ℝ}
    (hpL : (pL : ℝ) / (b4GSc : ℝ) ≤ p) (hpH : p ≤ (pH : ℝ) / (b4GSc : ℝ)) :
    (b4MulIvLo x pL pH : ℝ) / (b4GSc : ℝ) ≤ ((x : ℝ) / (b4GSc : ℝ)) * p := by
  have hG := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  unfold b4MulIvLo
  split_ifs with hx
  · have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h1 : (b4Fdiv (x * pL) b4GSc : ℝ) ≤ ((x : ℝ) * (pL : ℝ)) / (b4GSc : ℝ) := by
      simpa [Int.cast_mul] using b4Fdiv_le (x * pL) b4GSc hGi
    have h2 : (b4Fdiv (x * pL) b4GSc : ℝ) / (b4GSc : ℝ) ≤
        ((x : ℝ) / (b4GSc : ℝ)) * ((pL : ℝ) / (b4GSc : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have := (le_div_iff₀ hG).mp h1
      nlinarith only [hG, this]
    exact h2.trans (mul_le_mul_of_nonneg_left hpL (div_nonneg hxR hG.le))
  · push Not at hx
    have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast hx.le
    have h1 : (b4Fdiv (x * pH) b4GSc : ℝ) ≤ ((x : ℝ) * (pH : ℝ)) / (b4GSc : ℝ) := by
      simpa [Int.cast_mul] using b4Fdiv_le (x * pH) b4GSc hGi
    have h2 : (b4Fdiv (x * pH) b4GSc : ℝ) / (b4GSc : ℝ) ≤
        ((x : ℝ) / (b4GSc : ℝ)) * ((pH : ℝ) / (b4GSc : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have := (le_div_iff₀ hG).mp h1
      nlinarith only [hG, this]
    exact h2.trans (mul_le_mul_of_nonpos_left hpH (div_nonpos_of_nonpos_of_nonneg hxR hG.le))

theorem b4MulIvHi_sound (x pL pH : Int) {p : ℝ}
    (hpL : (pL : ℝ) / (b4GSc : ℝ) ≤ p) (hpH : p ≤ (pH : ℝ) / (b4GSc : ℝ)) :
    ((x : ℝ) / (b4GSc : ℝ)) * p ≤ (b4MulIvHi x pL pH : ℝ) / (b4GSc : ℝ) := by
  have hG := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  unfold b4MulIvHi
  split_ifs with hx
  · have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h1 : ((x : ℝ) * (pH : ℝ)) / (b4GSc : ℝ) ≤ (b4Cdiv (x * pH) b4GSc : ℝ) := by
      simpa [Int.cast_mul] using le_b4Cdiv (x * pH) b4GSc hGi
    have h2 : ((x : ℝ) / (b4GSc : ℝ)) * ((pH : ℝ) / (b4GSc : ℝ)) ≤
        (b4Cdiv (x * pH) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hG hG) hG]
      have := (div_le_iff₀ hG).mp h1
      nlinarith only [hG, this]
    exact (mul_le_mul_of_nonneg_left hpH (div_nonneg hxR hG.le)).trans h2
  · push Not at hx
    have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast hx.le
    have h1 : ((x : ℝ) * (pL : ℝ)) / (b4GSc : ℝ) ≤ (b4Cdiv (x * pL) b4GSc : ℝ) := by
      simpa [Int.cast_mul] using le_b4Cdiv (x * pL) b4GSc hGi
    have h2 : ((x : ℝ) / (b4GSc : ℝ)) * ((pL : ℝ) / (b4GSc : ℝ)) ≤
        (b4Cdiv (x * pL) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hG hG) hG]
      have := (div_le_iff₀ hG).mp h1
      nlinarith only [hG, this]
    exact (mul_le_mul_of_nonpos_left hpL (div_nonpos_of_nonpos_of_nonneg hxR hG.le)).trans h2

private lemma prod_in_corners {x xL xH y yL yH : ℝ}
    (hxL : xL ≤ x) (hxH : x ≤ xH) (hyL : yL ≤ y) (hyH : y ≤ yH) :
    min (min (xL * yL) (xL * yH)) (min (xH * yL) (xH * yH)) ≤ x * y ∧
    x * y ≤ max (max (xL * yL) (xL * yH)) (max (xH * yL) (xH * yH)) := by
  have hx_lo : min (xL * y) (xH * y) ≤ x * y := by
    rcases le_or_gt 0 y with hy | hy
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hxL hy)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxH hy.le)
  have hx_hi : x * y ≤ max (xL * y) (xH * y) := by
    rcases le_or_gt 0 y with hy | hy
    · exact (mul_le_mul_of_nonneg_right hxH hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hxL hy.le).trans (le_max_left _ _)
  have hy_lo : ∀ a : ℝ, min (a * yL) (a * yH) ≤ a * y := fun a => by
    rcases le_or_gt 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hyL ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyH ha.le)
  have hy_hi : ∀ a : ℝ, a * y ≤ max (a * yL) (a * yH) := fun a => by
    rcases le_or_gt 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left hyH ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hyL ha.le).trans (le_max_left _ _)
  exact ⟨(min_le_min (hy_lo xL) (hy_lo xH)).trans hx_lo,
         hx_hi.trans (max_le_max (hy_hi xL) (hy_hi xH))⟩

theorem b4Imul_sound (a b : Int × Int) {x y : ℝ}
    (hxL : (a.1 : ℝ) / (b4GSc : ℝ) ≤ x) (hxH : x ≤ (a.2 : ℝ) / (b4GSc : ℝ))
    (hyL : (b.1 : ℝ) / (b4GSc : ℝ) ≤ y) (hyH : y ≤ (b.2 : ℝ) / (b4GSc : ℝ)) :
    ((b4Imul a b).1 : ℝ) / (b4GSc : ℝ) ≤ x * y ∧
    x * y ≤ ((b4Imul a b).2 : ℝ) / (b4GSc : ℝ) := by
  have hG := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  have hc := prod_in_corners hxL hxH hyL hyH
  have hdiv : ∀ (p q : Int), ((p : ℝ) / (b4GSc : ℝ)) * ((q : ℝ) / (b4GSc : ℝ)) =
      ((p * q : Int) : ℝ) / ((b4GSc : ℝ) * (b4GSc : ℝ)) := fun p q => by push_cast; ring
  unfold b4Imul
  dsimp only
  constructor
  · have h1 := b4Fdiv_le (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) b4GSc hGi
    have h2 : (b4Fdiv (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) b4GSc : ℝ) / (b4GSc : ℝ) ≤
        ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) / ((b4GSc : ℝ) * (b4GSc : ℝ)) := by
      rw [div_le_div_iff₀ hG (mul_pos hG hG)]
      have := (le_div_iff₀ hG).mp h1
      nlinarith only [hG, this]
    refine h2.trans (le_trans ?_ hc.1)
    simp only [hdiv, Int.cast_min]
    have hnn : (0 : ℝ) < (b4GSc : ℝ) * (b4GSc : ℝ) := mul_pos hG hG
    rw [min_div_div_right hnn.le, min_div_div_right hnn.le, min_div_div_right hnn.le]
  · have h1 := le_b4Cdiv (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) b4GSc hGi
    have h2 : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) / ((b4GSc : ℝ) * (b4GSc : ℝ)) ≤
        (b4Cdiv (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hG hG) hG]
      have := (div_le_iff₀ hG).mp h1
      nlinarith only [hG, this]
    refine (hc.2.trans ?_).trans h2
    simp only [hdiv, Int.cast_max]
    have hnn : (0 : ℝ) < (b4GSc : ℝ) * (b4GSc : ℝ) := mul_pos hG hG
    rw [max_div_div_right hnn.le, max_div_div_right hnn.le, max_div_div_right hnn.le]

theorem b4SqIv_sound {lo hi : Nat} {x : ℝ}
    (hxL : (lo : ℝ) / (b4PSc : ℝ) ≤ x) (hxH : x ≤ (hi : ℝ) / (b4PSc : ℝ)) :
    ((b4SqIv lo hi).1 : ℝ) / (b4PSc : ℝ) ≤ x ^ 2 ∧
    x ^ 2 ≤ ((b4SqIv lo hi).2 : ℝ) / (b4PSc : ℝ) := by
  have hP := b4PSc_pos
  have hPn : 0 < b4PSc := by decide
  have hlo_nn : 0 ≤ (lo : ℝ) / (b4PSc : ℝ) := by positivity
  have hx_nn : 0 ≤ x := hlo_nn.trans hxL
  unfold b4SqIv
  constructor
  · have h1 := nat_div_le_real (lo * lo) b4PSc hPn
    have h2 : (((lo * lo) / b4PSc : Nat) : ℝ) / (b4PSc : ℝ) ≤ ((lo : ℝ) / (b4PSc : ℝ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hP (sq_pos_of_pos hP)]
      have h1' := (le_div_iff₀ hP).mp h1
      push_cast at h1'
      nlinarith only [hP, h1']
    exact h2.trans (pow_le_pow_left₀ hlo_nn hxL 2)
  · have h1 := real_le_nat_cdiv (hi * hi) b4PSc hPn
    have h2 : ((hi : ℝ) / (b4PSc : ℝ)) ^ 2 ≤ (((hi * hi + b4PSc - 1) / b4PSc : Nat) : ℝ) / (b4PSc : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hP) hP]
      have h1' := (div_le_iff₀ hP).mp h1
      push_cast at h1'
      nlinarith only [hP, h1']
    exact (pow_le_pow_left₀ hx_nn hxH 2).trans h2

theorem b4PowIv_sound (n : Nat) :
    ∀ {lo hi : Nat} {x : ℝ},
      (lo : ℝ) / (b4PSc : ℝ) ≤ x → x ≤ (hi : ℝ) / (b4PSc : ℝ) →
      ((b4PowIv lo hi n).1 : ℝ) / (b4PSc : ℝ) ≤ x ^ (2 ^ n) ∧
      x ^ (2 ^ n) ≤ ((b4PowIv lo hi n).2 : ℝ) / (b4PSc : ℝ) := by
  induction n with
  | zero =>
    intro lo hi x hL hH
    simpa [b4PowIv] using ⟨hL, hH⟩
  | succ n ih =>
    intro lo hi x hL hH
    have hsq := b4SqIv_sound hL hH
    have hnext := ih hsq.1 hsq.2
    have hp : (x ^ 2) ^ (2 ^ n) = x ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, pow_succ']
    simpa [b4PowIv, hp] using hnext


private noncomputable def altExpSum (u : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_altExpSum (N : ℕ) (u : ℝ) :
    HasDerivAt (fun t => altExpSum t (N + 1)) (-altExpSum u N) u := by
  unfold altExpSum
  have hsplit : (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ)) =
      fun t => 1 + ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    ext t; rw [Finset.sum_range_succ', add_comm]; simp
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-1 : ℝ) ^ k * u ^ k / (k.factorial : ℝ))) u := by
    intro k _
    have hp := ((hasDerivAt_pow (k + 1) u).const_mul ((-1 : ℝ) ^ (k + 1))).div_const ((k + 1).factorial : ℝ)
    refine hp.congr_deriv ?_
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, hfac, pow_succ]
    field_simp [hk1, hfk]
  have hsum := (hasDerivAt_const u (1 : ℝ)).add (HasDerivAt.fun_sum hterm)
  refine hsum.congr_deriv ?_
  rw [zero_add, Finset.sum_neg_distrib]

private lemma altExpSum_bounds : ∀ N : ℕ, ∀ u : ℝ, 0 ≤ u →
    (Even N → altExpSum u N ≤ Real.exp (-u)) ∧
    (Odd N → Real.exp (-u) ≤ altExpSum u N) := by
  intro N
  induction N with
  | zero =>
    intro u _
    exact ⟨fun _ => by simp [altExpSum, (Real.exp_pos (-u)).le], fun h => by simp at h⟩
  | succ N ih =>
    intro u hu
    have h0 : altExpSum 0 (N + 1) = 1 := by
      unfold altExpSum; rw [Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
    have hde : ∀ t : ℝ, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
      intro t
      have hc : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      exact hc.congr_deriv (by ring)
    constructor
    · intro hEv
      have hOd : Odd N := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEv)
      let g : ℝ → ℝ := fun t => Real.exp (-t) - altExpSum t (N + 1)
      have hdg : ∀ t : ℝ, HasDerivAt g (altExpSum t N - Real.exp (-t)) t := fun t =>
        ((hde t).sub (hasDerivAt_altExpSum N t)).congr_deriv (by ring)
      have hmono : MonotoneOn g (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hdg t).continuousAt.continuousWithinAt)
          (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hdg t).deriv]
            have := (ih t (interior_subset ht)).2 hOd
            linarith)
      have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
      dsimp only [g] at hge
      rw [neg_zero, Real.exp_zero, h0, sub_self] at hge
      linarith
    · intro hOd
      have hEv : Even N := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOd)
      let g : ℝ → ℝ := fun t => altExpSum t (N + 1) - Real.exp (-t)
      have hdg : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - altExpSum t N) t := fun t =>
        ((hasDerivAt_altExpSum N t).sub (hde t)).congr_deriv (by ring)
      have hmono : MonotoneOn g (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hdg t).continuousAt.continuousWithinAt)
          (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hdg t).deriv]
            have := (ih t (interior_subset ht)).1 hEv
            linarith)
      have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
      dsimp only [g] at hge
      rw [neg_zero, Real.exp_zero, h0, sub_self] at hge
      linarith

private lemma b4ExpNeg16Aux_sound (num d16 : Nat) (hd16 : 0 < d16) :
    ∀ (rem : Nat), rem ≤ 15 →
    ∀ (tLo tHi : Nat) (sLo sHi hi14 : Int),
      let u := (num : ℝ) / (d16 : ℝ)
      let m := 15 - rem
      (tLo : ℝ) / (b4PSc : ℝ) ≤ u ^ m / (m.factorial : ℝ) →
      u ^ m / (m.factorial : ℝ) ≤ (tHi : ℝ) / (b4PSc : ℝ) →
      (sLo : ℝ) / (b4PSc : ℝ) ≤ altExpSum u (m + 1) →
      altExpSum u (m + 1) ≤ (sHi : ℝ) / (b4PSc : ℝ) →
      (rem ≤ 1 → altExpSum u 15 ≤ (hi14 : ℝ) / (b4PSc : ℝ)) →
      let res := b4ExpNeg16Aux num d16 rem tLo tHi sLo sHi hi14
      (res.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(16 * u)) ∧
      Real.exp (-(16 * u)) ≤ (res.2 : ℝ) / (b4GSc : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro _ tLo tHi sLo sHi hi14 u m _ _ hsLo _ hhi14
    have hm15 : m = 15 := rfl
    rw [hm15] at hsLo
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have h16 : altExpSum u 16 ≤ Real.exp (-u) := (altExpSum_bounds 16 u hu_nn).1 (by decide)
    have h15 : Real.exp (-u) ≤ altExpSum u 15 := (altExpSum_bounds 15 u hu_nn).2 (by decide)
    have hP := b4PSc_pos
    have hD := b4PDiv_pos
    have hDn : 0 < b4PDiv := by decide
    have hG := b4GSc_pos
    have hPDG : (b4PSc : ℝ) = (b4PDiv : ℝ) * (b4GSc : ℝ) := by norm_num [b4PSc, b4PDiv, b4GSc]
    have hlo : (sLo.toNat : ℝ) / (b4PSc : ℝ) ≤ Real.exp (-u) := by
      by_cases h0 : 0 ≤ sLo
      · have hcast : (sLo.toNat : ℝ) = (sLo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [hcast]; exact hsLo.trans h16
      · have hzero : sLo.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge h0)
        rw [hzero]; simp [(Real.exp_pos (-u)).le]
    have hhi_real : Real.exp (-u) ≤ (hi14 : ℝ) / (b4PSc : ℝ) := h15.trans (hhi14 (by omega))
    have hhi_nn : 0 ≤ hi14 := by
      have : (0 : ℝ) < (hi14 : ℝ) / (b4PSc : ℝ) := lt_of_lt_of_le (Real.exp_pos (-u)) hhi_real
      have : (0 : ℝ) ≤ (hi14 : ℝ) := (div_pos_iff_of_pos_right hP).mp this |>.le
      exact_mod_cast this
    have hhi : Real.exp (-u) ≤ (hi14.toNat : ℝ) / (b4PSc : ℝ) := by
      have hcast : (hi14.toNat : ℝ) = (hi14 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi_nn
      rw [hcast]; exact hhi_real
    have hpow := b4PowIv_sound 4 hlo hhi
    have hexp16 : (Real.exp (-u)) ^ (2 ^ 4) = Real.exp (-(16 * u)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp16] at hpow
    dsimp only [b4ExpNeg16Aux]
    set r := b4PowIv sLo.toNat hi14.toNat 4
    constructor
    · have h1 := nat_div_le_real r.1 b4PDiv hDn
      have h2 : ((r.1 / b4PDiv : Nat) : ℝ) / (b4GSc : ℝ) ≤ (r.1 : ℝ) / (b4PSc : ℝ) := by
        rw [hPDG, div_le_div_iff₀ hG (mul_pos hD hG)]
        have := (le_div_iff₀ hD).mp h1
        nlinarith only [hG, this]
      exact h2.trans hpow.1
    · have h1 := real_le_nat_cdiv r.2 b4PDiv hDn
      have h2 : (r.2 : ℝ) / (b4PSc : ℝ) ≤ (((r.2 + b4PDiv - 1) / b4PDiv : Nat) : ℝ) / (b4GSc : ℝ) := by
        rw [hPDG, div_le_div_iff₀ (mul_pos hD hG) hG]
        have := (div_le_iff₀ hD).mp h1
        nlinarith only [hG, this]
      exact hpow.2.trans h2
  | succ rem ih =>
    intro hrem tLo tHi sLo sHi hi14 u m htLo htHi hsLo hsHi hhi14
    have hP := b4PSc_pos
    have hd16R : (0 : ℝ) < (d16 : ℝ) := by exact_mod_cast hd16
    set j := 15 - rem
    have hj_eq : j = m + 1 := by dsimp only [j, m]; omega
    have hj_pos : 0 < j := by omega
    have hdj_pos : 0 < d16 * j := Nat.mul_pos hd16 hj_pos
    have hdjR : (0 : ℝ) < ((d16 * j : Nat) : ℝ) := by exact_mod_cast hdj_pos
    set tLo' := (tLo * num) / (d16 * j)
    set tHi' := (tHi * num + d16 * j - 1) / (d16 * j)
    have hterm_rec : u ^ j / (j.factorial : ℝ) =
        (u ^ m / (m.factorial : ℝ)) * ((num : ℝ) / ((d16 * j : Nat) : ℝ)) := by
      rw [hj_eq, pow_succ, Nat.factorial_succ]
      push_cast [u]
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hd16R.ne', hfm, hm1]
    have htLo' : (tLo' : ℝ) / (b4PSc : ℝ) ≤ u ^ j / (j.factorial : ℝ) := by
      have h1 := nat_div_le_real (tLo * num) (d16 * j) hdj_pos
      have h2 : (tLo' : ℝ) / (b4PSc : ℝ) ≤ ((tLo : ℝ) / (b4PSc : ℝ)) * ((num : ℝ) / ((d16 * j : Nat) : ℝ)) := by
        dsimp only [tLo']
        rw [div_mul_div_comm, div_le_div_iff₀ hP (mul_pos hP hdjR)]
        have h1' : (((tLo * num) / (d16 * j) : Nat) : ℝ) * ((d16 * j : Nat) : ℝ) ≤ (tLo : ℝ) * (num : ℝ) :=
          ((le_div_iff₀ hdjR).mp h1).trans_eq (Nat.cast_mul tLo num)
        have hm := mul_le_mul_of_nonneg_right h1' hP.le
        have hL : (((tLo * num) / (d16 * j) : Nat) : ℝ) * ((b4PSc : ℝ) * ((d16 * j : Nat) : ℝ)) =
            (((tLo * num) / (d16 * j) : Nat) : ℝ) * ((d16 * j : Nat) : ℝ) * (b4PSc : ℝ) := by ring
        linarith only [hm, hL]
      rw [hterm_rec]
      exact h2.trans (mul_le_mul_of_nonneg_right htLo (by positivity))
    have htHi' : u ^ j / (j.factorial : ℝ) ≤ (tHi' : ℝ) / (b4PSc : ℝ) := by
      have h1 := real_le_nat_cdiv (tHi * num) (d16 * j) hdj_pos
      have h2 : ((tHi : ℝ) / (b4PSc : ℝ)) * ((num : ℝ) / ((d16 * j : Nat) : ℝ)) ≤ (tHi' : ℝ) / (b4PSc : ℝ) := by
        dsimp only [tHi']
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hP hdjR) hP]
        have h1' : ((tHi * num : Nat) : ℝ) ≤ (((tHi * num + d16 * j - 1) / (d16 * j) : Nat) : ℝ) * ((d16 * j : Nat) : ℝ) :=
          (div_le_iff₀ hdjR).mp h1
        have hm := mul_le_mul_of_nonneg_right h1' hP.le
        rw [Nat.cast_mul] at hm
        linarith only [hm]
      rw [hterm_rec]
      exact (mul_le_mul_of_nonneg_right htHi (by positivity)).trans h2
    have hsum_rec : altExpSum u (j + 1) =
        altExpSum u (m + 1) + (-1 : ℝ) ^ j * (u ^ j / (j.factorial : ℝ)) := by
      rw [hj_eq]; unfold altExpSum; rw [Finset.sum_range_succ]; ring
    set sLo' : Int := if j % 2 == 1 then sLo - (tHi' : Int) else sLo + (tLo' : Int)
    set sHi' : Int := if j % 2 == 1 then sHi - (tLo' : Int) else sHi + (tHi' : Int)
    set hi14' : Int := if j == 14 then sHi' else hi14
    have hsLo' : (sLo' : ℝ) / (b4PSc : ℝ) ≤ altExpSum u (j + 1) := by
      rw [hsum_rec]; dsimp only [sLo']
      split_ifs with hpar
      · have hmod : j % 2 = 1 := by simpa using hpar
        rw [(Nat.odd_iff.mpr hmod).neg_one_pow, Int.cast_sub, sub_div, Int.cast_natCast]; linarith
      · have hmod : j % 2 = 0 := by have hne : j % 2 ≠ 1 := (by simpa using hpar); omega
        rw [(Nat.even_iff.mpr hmod).neg_one_pow, Int.cast_add, add_div, Int.cast_natCast]; linarith
    have hsHi' : altExpSum u (j + 1) ≤ (sHi' : ℝ) / (b4PSc : ℝ) := by
      rw [hsum_rec]; dsimp only [sHi']
      split_ifs with hpar
      · have hmod : j % 2 = 1 := by simpa using hpar
        rw [(Nat.odd_iff.mpr hmod).neg_one_pow, Int.cast_sub, sub_div, Int.cast_natCast]; linarith
      · have hmod : j % 2 = 0 := by have hne : j % 2 ≠ 1 := (by simpa using hpar); omega
        rw [(Nat.even_iff.mpr hmod).neg_one_pow, Int.cast_add, add_div, Int.cast_natCast]; linarith
    have hhi14' : rem ≤ 1 → altExpSum u 15 ≤ (hi14' : ℝ) / (b4PSc : ℝ) := by
      intro hr1
      by_cases hr0 : rem = 0
      · have hne : (j == 14) = false := by simp only [beq_eq_false_iff_ne]; dsimp only [j]; omega
        dsimp only [hi14']; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hhi14 (by omega)
      · have hr_eq : rem = 1 := by omega
        have hj14 : j = 14 := by dsimp only [j]; omega
        dsimp only [hi14']; simp only [hj14, beq_self_eq_true, ↓reduceIte]
        simpa [hj14] using hsHi'
    exact ih (by omega) tLo' tHi' sLo' sHi' hi14' htLo' htHi' hsLo' hsHi' hhi14'

theorem b4ExpNeg16_sound (num den : Nat) (hden : 0 < den) :
    ((b4ExpNeg16 num den).1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) ∧
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((b4ExpNeg16 num den).2 : ℝ) / (b4GSc : ℝ) := by
  have hd16 : 0 < 16 * den := by omega
  have hP := b4PSc_pos
  have h := b4ExpNeg16Aux_sound num (16 * den) hd16 15 le_rfl b4PSc b4PSc
    (b4PSc : Int) (b4PSc : Int) (b4PSc : Int)
    (by simp [div_self hP.ne']) (by simp [div_self hP.ne'])
    (by simp [altExpSum, div_self hP.ne']) (by simp [altExpSum, div_self hP.ne'])
    (by omega)
  have hu : 16 * ((num : ℝ) / ((16 * den : Nat) : ℝ)) = (num : ℝ) / (den : ℝ) := by
    push_cast; have hdR : (den : ℝ) ≠ 0 := by positivity
    field_simp [hdR]
  rw [hu] at h
  exact h

private lemma exp_le_quad_on_0_12 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 6 / 5) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound' (x := u / 2) (by linarith) (by linarith) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb
  have heq : Real.exp u = (Real.exp (u / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [heq]
  have hp : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 36 := by linarith
  have hsq : (Real.exp (u / 2)) ^ 2 ≤ (1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 36) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hp 2
  have hpoly : (1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 36) ^ 2 ≤ 1 + u + u ^ 2 := by
    have hdiff : (1 + u + u ^ 2) - (1 + u / 2 + u ^ 2 / 8 + u ^ 3 / 36) ^ 2 =
        u ^ 2 * (1 / 2 - (13 / 72) * u - (25 / 576) * u ^ 2 - (1 / 144) * u ^ 3 - (1 / 1296) * u ^ 4) := by ring
    have hu2 : u ^ 2 ≤ 36 / 25 := by nlinarith
    have hu3 : u ^ 3 ≤ 216 / 125 := by nlinarith
    have hu4 : u ^ 4 ≤ 1296 / 625 := by nlinarith
    have hfac : 0 ≤ 1 / 2 - (13 / 72) * u - (25 / 576) * u ^ 2 - (1 / 144) * u ^ 3 - (1 / 1296) * u ^ 4 := by
      linarith
    have := mul_nonneg (sq_nonneg u) hfac
    linarith
  exact hsq.trans hpoly

private lemma exp_le_poly_double_tail : ∀ m : ℕ, 2 ≤ m → ∀ u : ℝ, 0 ≤ u → u ≤ 6 / 5 →
    Real.exp u ≤ (∑ k ∈ Finset.range m, u ^ k / (k.factorial : ℝ)) + 2 * (u ^ m / (m.factorial : ℝ)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro u hu0 hu1
    by_cases hm2 : m + 1 = 2
    · rw [hm2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
      linarith [exp_le_quad_on_0_12 hu0 hu1]
    · have hm_ge2 : 2 ≤ m := by omega
      let P : ℝ → ℝ := fun t =>
        (∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ)) + 2 * (t ^ (m + 1) / ((m + 1).factorial : ℝ))
      let Q : ℝ → ℝ := fun t =>
        (∑ k ∈ Finset.range m, t ^ k / (k.factorial : ℝ)) + 2 * (t ^ m / (m.factorial : ℝ))
      have hdP : ∀ t : ℝ, HasDerivAt P (Q t) t := by
        intro t
        have hsum_eq : (fun x : ℝ => ∑ k ∈ Finset.range (m + 1), x ^ k / (k.factorial : ℝ)) =
            fun x => 1 + ∑ k ∈ Finset.range m, x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          ext x; rw [Finset.sum_range_succ', add_comm]; simp
        have hd1 : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (m + 1), x ^ k / (k.factorial : ℝ))
            (∑ k ∈ Finset.range m, t ^ k / (k.factorial : ℝ)) t := by
          rw [hsum_eq]
          have hterm : ∀ k ∈ Finset.range m,
              HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1).factorial : ℝ)) (t ^ k / (k.factorial : ℝ)) t := by
            intro k _
            refine ((hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
            have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_succ k
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
            rw [Nat.add_sub_cancel, hfac]; field_simp [hk1, hfk]
          exact (HasDerivAt.fun_sum hterm).const_add (1 : ℝ)
        have hd2 : HasDerivAt (fun x : ℝ => 2 * (x ^ (m + 1) / ((m + 1).factorial : ℝ)))
            (2 * (t ^ m / (m.factorial : ℝ))) t := by
          refine (((hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)).const_mul 2).congr_deriv ?_
          have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ m
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
          rw [Nat.add_sub_cancel, hfac]; field_simp [hm1, hfm]
        exact hd1.add hd2
      let g : ℝ → ℝ := fun t => P t - Real.exp t
      have hdg : ∀ t : ℝ, HasDerivAt g (Q t - Real.exp t) t := fun t => (hdP t).sub (Real.hasDerivAt_exp t)
      have hmono : MonotoneOn g (Icc 0 (6 / 5)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (6 / 5))
          (fun t _ => (hdg t).continuousAt.continuousWithinAt)
          (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hdg t).deriv]
            have hmem := interior_subset ht
            linarith [ih hm_ge2 t hmem.1 hmem.2])
      have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
      have hg0 : g 0 = 0 := by
        dsimp only [g, P]
        rw [Finset.sum_range_succ', Real.exp_zero]
        simp
      rw [hg0] at hge
      dsimp only [g, P] at hge
      linarith

private lemma b4ExpPos8Aux_sound (ySc d8 : Nat) (hd8 : 0 < d8) (hu12 : (ySc : ℝ) / (d8 : ℝ) ≤ 6 / 5) :
    ∀ (rem : Nat), rem ≤ 14 →
    ∀ (tLo tHi sLo sHi : Nat),
      let u := (ySc : ℝ) / (d8 : ℝ)
      let m := 14 - rem
      (tLo : ℝ) / (b4PSc : ℝ) ≤ u ^ m / (m.factorial : ℝ) →
      u ^ m / (m.factorial : ℝ) ≤ (tHi : ℝ) / (b4PSc : ℝ) →
      (rem = 0 → (sLo : ℝ) / (b4PSc : ℝ) ≤ ∑ k ∈ Finset.range 14, u ^ k / (k.factorial : ℝ)) →
      (rem = 0 → (∑ k ∈ Finset.range 14, u ^ k / (k.factorial : ℝ)) + 2 * (u ^ 14 / ((14 : ℕ).factorial : ℝ)) ≤ (sHi : ℝ) / (b4PSc : ℝ)) →
      (0 < rem → (sLo : ℝ) / (b4PSc : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), u ^ k / (k.factorial : ℝ)) →
      (0 < rem → ∑ k ∈ Finset.range (m + 1), u ^ k / (k.factorial : ℝ) ≤ (sHi : ℝ) / (b4PSc : ℝ)) →
      let res := b4ExpPos8Aux ySc d8 rem tLo tHi sLo sHi
      (res.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (8 * u) ∧
      Real.exp (8 * u) ≤ (res.2 : ℝ) / (b4GSc : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro _ tLo tHi sLo sHi u _ _ _ hsLo0 hsHi0 _ _
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hlo : (sLo : ℝ) / (b4PSc : ℝ) ≤ Real.exp u :=
      (hsLo0 rfl).trans (Real.sum_le_exp_of_nonneg hu_nn 14)
    have hhi : Real.exp u ≤ (sHi : ℝ) / (b4PSc : ℝ) :=
      (exp_le_poly_double_tail 14 (by decide) u hu_nn hu12).trans (hsHi0 rfl)
    have hpow := b4PowIv_sound 3 hlo hhi
    have hexp8 : (Real.exp u) ^ (2 ^ 3) = Real.exp (8 * u) := by
      simpa using (Real.exp_nat_mul u 8).symm
    rw [hexp8] at hpow
    dsimp only [b4ExpPos8Aux]
    set r := b4PowIv sLo sHi 3
    have hD := b4PDiv_pos
    have hDn : 0 < b4PDiv := by decide
    have hG := b4GSc_pos
    have hPDG : (b4PSc : ℝ) = (b4PDiv : ℝ) * (b4GSc : ℝ) := by norm_num [b4PSc, b4PDiv, b4GSc]
    constructor
    · have h1 := nat_div_le_real r.1 b4PDiv hDn
      have h2 : ((r.1 / b4PDiv : Nat) : ℝ) / (b4GSc : ℝ) ≤ (r.1 : ℝ) / (b4PSc : ℝ) := by
        rw [hPDG, div_le_div_iff₀ hG (mul_pos hD hG)]
        have := (le_div_iff₀ hD).mp h1
        nlinarith only [hG, this]
      exact h2.trans hpow.1
    · have h1 := real_le_nat_cdiv r.2 b4PDiv hDn
      have h2 : (r.2 : ℝ) / (b4PSc : ℝ) ≤ (((r.2 + b4PDiv - 1) / b4PDiv : Nat) : ℝ) / (b4GSc : ℝ) := by
        rw [hPDG, div_le_div_iff₀ (mul_pos hD hG) hG]
        have := (div_le_iff₀ hD).mp h1
        nlinarith only [hG, this]
      exact hpow.2.trans h2
  | succ rem ih =>
    intro hrem tLo tHi sLo sHi u m htLo htHi _ _ hsLoP hsHiP
    have hP := b4PSc_pos
    have hd8R : (0 : ℝ) < (d8 : ℝ) := by exact_mod_cast hd8
    set j := 14 - rem
    have hj_eq : j = m + 1 := by dsimp only [j, m]; omega
    have hj_pos : 0 < j := by omega
    have hdj_pos : 0 < d8 * j := Nat.mul_pos hd8 hj_pos
    have hdjR : (0 : ℝ) < ((d8 * j : Nat) : ℝ) := by exact_mod_cast hdj_pos
    set tLo' := (tLo * ySc) / (d8 * j)
    set tHi' := (tHi * ySc + d8 * j - 1) / (d8 * j)
    have hterm_rec : u ^ j / (j.factorial : ℝ) =
        (u ^ m / (m.factorial : ℝ)) * ((ySc : ℝ) / ((d8 * j : Nat) : ℝ)) := by
      rw [hj_eq, pow_succ, Nat.factorial_succ]
      push_cast [u]
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hd8R.ne', hfm, hm1]
    have htLo' : (tLo' : ℝ) / (b4PSc : ℝ) ≤ u ^ j / (j.factorial : ℝ) := by
      have h1 := nat_div_le_real (tLo * ySc) (d8 * j) hdj_pos
      have h2 : (tLo' : ℝ) / (b4PSc : ℝ) ≤ ((tLo : ℝ) / (b4PSc : ℝ)) * ((ySc : ℝ) / ((d8 * j : Nat) : ℝ)) := by
        dsimp only [tLo']
        rw [div_mul_div_comm, div_le_div_iff₀ hP (mul_pos hP hdjR)]
        have h1' : (((tLo * ySc) / (d8 * j) : Nat) : ℝ) * ((d8 * j : Nat) : ℝ) ≤ (tLo : ℝ) * (ySc : ℝ) :=
          ((le_div_iff₀ hdjR).mp h1).trans_eq (Nat.cast_mul tLo ySc)
        have hm := mul_le_mul_of_nonneg_right h1' hP.le
        have hL : (((tLo * ySc) / (d8 * j) : Nat) : ℝ) * ((b4PSc : ℝ) * ((d8 * j : Nat) : ℝ)) =
            (((tLo * ySc) / (d8 * j) : Nat) : ℝ) * ((d8 * j : Nat) : ℝ) * (b4PSc : ℝ) := by ring
        linarith only [hm, hL]
      rw [hterm_rec]
      exact h2.trans (mul_le_mul_of_nonneg_right htLo (by positivity))
    have htHi' : u ^ j / (j.factorial : ℝ) ≤ (tHi' : ℝ) / (b4PSc : ℝ) := by
      have h1 := real_le_nat_cdiv (tHi * ySc) (d8 * j) hdj_pos
      have h2 : ((tHi : ℝ) / (b4PSc : ℝ)) * ((ySc : ℝ) / ((d8 * j : Nat) : ℝ)) ≤ (tHi' : ℝ) / (b4PSc : ℝ) := by
        dsimp only [tHi']
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hP hdjR) hP]
        have h1' : ((tHi * ySc : Nat) : ℝ) ≤ (((tHi * ySc + d8 * j - 1) / (d8 * j) : Nat) : ℝ) * ((d8 * j : Nat) : ℝ) :=
          (div_le_iff₀ hdjR).mp h1
        have hm := mul_le_mul_of_nonneg_right h1' hP.le
        rw [Nat.cast_mul] at hm
        linarith only [hm]
      rw [hterm_rec]
      exact (mul_le_mul_of_nonneg_right htHi (by positivity)).trans h2
    have hLprev := hsLoP (by omega)
    have hHprev := hsHiP (by omega)
    set sLo' := if j ≤ 13 then sLo + tLo' else sLo
    set sHi' := if j ≤ 13 then sHi + tHi' else sHi + 2 * tHi'
    refine ih (by omega) tLo' tHi' sLo' sHi' htLo' htHi' ?_ ?_ ?_ ?_
    · intro hr0
      have hj14 : j = 14 := by dsimp only [j]; omega
      have hm13 : m = 13 := by omega
      dsimp only [sLo']; simp only [show ¬(j ≤ 13) by omega, ↓reduceIte]
      simpa [hm13] using hLprev
    · intro hr0
      have hj14 : j = 14 := by dsimp only [j]; omega
      have hm13 : m = 13 := by omega
      dsimp only [sHi']; simp only [show ¬(j ≤ 13) by omega, ↓reduceIte]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc]
      rw [hm13] at hHprev
      rw [hj14] at htHi'
      linarith
    · intro hrp
      have hj13 : j ≤ 13 := by dsimp only [j]; omega
      dsimp only [sLo']; simp only [hj13, ↓reduceIte]
      rw [Nat.cast_add, add_div, hj_eq, Finset.sum_range_succ]
      rw [hj_eq] at htLo'
      linarith
    · intro hrp
      have hj13 : j ≤ 13 := by dsimp only [j]; omega
      dsimp only [sHi']; simp only [hj13, ↓reduceIte]
      rw [Nat.cast_add, add_div, hj_eq, Finset.sum_range_succ]
      rw [hj_eq] at htHi'
      linarith

theorem b4ExpPos8_sound (ySc : Nat) (hy : ySc ≤ 9600000000) :
    ((b4ExpPos8 ySc).1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp ((ySc : ℝ) / (b4GSc : ℝ)) ∧
    Real.exp ((ySc : ℝ) / (b4GSc : ℝ)) ≤ ((b4ExpPos8 ySc).2 : ℝ) / (b4GSc : ℝ) := by
  have hd8 : 0 < 8 * 1000000000 := by decide
  have hu12 : (ySc : ℝ) / ((8 * 1000000000 : Nat) : ℝ) ≤ 6 / 5 := by
    have hyR : (ySc : ℝ) ≤ 9600000000 := by exact_mod_cast hy
    push_cast; linarith
  have hP := b4PSc_pos
  have h := b4ExpPos8Aux_sound ySc (8 * 1000000000) hd8 hu12 14 le_rfl b4PSc b4PSc b4PSc b4PSc
    (by simp [div_self hP.ne']) (by simp [div_self hP.ne'])
    (by omega) (by omega)
    (fun _ => by simp [div_self hP.ne']) (fun _ => by simp [div_self hP.ne'])
  have hu : 8 * ((ySc : ℝ) / ((8 * 1000000000 : Nat) : ℝ)) = (ySc : ℝ) / (b4GSc : ℝ) := by
    unfold b4GSc; push_cast; ring
  rw [hu] at h
  exact h


theorem b4A0_sound :
    (b4A0Lo : ℝ) / (b4GSc : ℝ) ≤ Real.sqrt (2 / Real.pi) ∧
    Real.sqrt (2 / Real.pi) ≤ (b4A0Hi : ℝ) / (b4GSc : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold b4A0Lo b4A0Hi b4GSc
  constructor
  · rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hpi]
    nlinarith only [hhi]
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hpi]
    nlinarith only [hlo]

theorem b4InvS2_sound :
    (b4InvS2Lo : ℝ) / (b4GSc : ℝ) ≤ (Real.sqrt 2)⁻¹ ∧
    (Real.sqrt 2)⁻¹ ≤ (b4InvS2Hi : ℝ) / (b4GSc : ℝ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold b4InvS2Lo b4InvS2Hi b4GSc
  constructor
  · rw [le_inv_comm₀ (by norm_num) hs2]
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩
  · rw [inv_le_comm₀ hs2 (by norm_num)]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem b4LogA_sound :
    (b4LogALo : ℝ) / (b4GSc : ℝ) ≤ Real.log (3 / 5) ∧
    Real.log (3 / 5) ≤ (b4LogAHi : ℝ) / (b4GSc : ℝ) := by
  have hok := b4Scalars_ok
  unfold b4CheckScalars at hok
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, _⟩, _⟩, _⟩, _⟩, hnegL⟩, hnegH⟩ := hok
  have heL := b4ExpPos8_sound b4NegLogALo (by decide)
  have heH := b4ExpPos8_sound b4NegLogAHi (by decide)
  have hG := b4GSc_pos
  have ha1R : ((b4ExpPos8 b4NegLogALo).2 : ℝ) * 3 ≤ 5 * (b4GSc : ℝ) := by
    unfold b4GSc; exact_mod_cast ha1
  have ha2R : 5 * (b4GSc : ℝ) ≤ ((b4ExpPos8 b4NegLogAHi).1 : ℝ) * 3 := by
    unfold b4GSc; exact_mod_cast ha2
  have h1 : Real.exp ((b4NegLogALo : ℝ) / (b4GSc : ℝ)) ≤ 5 / 3 := by
    have : ((b4ExpPos8 b4NegLogALo).2 : ℝ) / (b4GSc : ℝ) ≤ 5 / 3 := by
      rw [div_le_div_iff₀ hG (by norm_num)]; linarith
    exact heL.2.trans this
  have h2 : 5 / 3 ≤ Real.exp ((b4NegLogAHi : ℝ) / (b4GSc : ℝ)) := by
    have : 5 / 3 ≤ ((b4ExpPos8 b4NegLogAHi).1 : ℝ) / (b4GSc : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hG]; linarith
    exact this.trans heH.1
  have hlog_inv : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hlog1 : (b4NegLogALo : ℝ) / (b4GSc : ℝ) ≤ Real.log (5 / 3) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact h1
  have hlog2 : Real.log (5 / 3) ≤ (b4NegLogAHi : ℝ) / (b4GSc : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact h2
  rw [hnegL, hnegH, hlog_inv]
  push_cast
  simp only [neg_div]
  constructor <;> linarith

theorem b4LogB_sound :
    (b4LogBLo : ℝ) / (b4GSc : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (b4LogBHi : ℝ) / (b4GSc : ℝ) := by
  have hok := b4Scalars_ok
  unfold b4CheckScalars at hok
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hb1⟩, hb2⟩, _⟩, _⟩, _⟩, _⟩ := hok
  have heL := b4ExpPos8_sound b4LogBLo.toNat (by decide)
  have heH := b4ExpPos8_sound b4LogBHi.toNat (by decide)
  have hG := b4GSc_pos
  have hb1R : ((b4ExpPos8 b4LogBLo.toNat).2 : ℝ) ≤ 2 * (b4GSc : ℝ) := by
    unfold b4GSc; exact_mod_cast hb1
  have hb2R : 2 * (b4GSc : ℝ) ≤ ((b4ExpPos8 b4LogBHi.toNat).1 : ℝ) := by
    unfold b4GSc; exact_mod_cast hb2
  have hcastL : (b4LogBLo.toNat : ℝ) = (b4LogBLo : ℝ) := by norm_num [b4LogBLo]
  have hcastH : (b4LogBHi.toNat : ℝ) = (b4LogBHi : ℝ) := by norm_num [b4LogBHi]
  rw [hcastL] at heL; rw [hcastH] at heH
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    exact heL.2.trans ((div_le_iff₀ hG).mpr hb1R)
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    exact ((le_div_iff₀ hG).mpr hb2R).trans heH.1

theorem c2pt_log_ten_thirds_ge :
    (347670 : ℝ) / 1000000 ≤ c2pt (Real.log (10 / 3)) := by
  have hL_eq : Real.log (10 / 3 : ℝ) = Real.log 2 - Real.log (3 / 5) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hA := b4LogA_sound
  have hB := b4LogB_sound
  unfold b4LogALo b4LogAHi b4GSc at hA
  unfold b4LogBLo b4LogBHi b4GSc at hB
  have hL_lo : (1203972800 : ℝ) / 1000000000 ≤ Real.log (10 / 3) := by
    rw [hL_eq]; linarith [hA.2, hB.1]
  have hL_hi : Real.log (10 / 3) ≤ (1203972808 : ℝ) / 1000000000 := by
    rw [hL_eq]; linarith [hA.1, hB.2]
  have hexp : Real.exp (-Real.log (10 / 3 : ℝ)) = 3 / 10 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  unfold c2pt
  rw [hexp]
  set L := Real.log (10 / 3 : ℝ)
  have hL_pos : 0 < L := by linarith
  rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]
  nlinarith only [hL_lo, hL_hi]


lemma stdGaussPdf_two_eq (t : ℝ) :
    2 * stdGaussPdf t = Real.sqrt (2 / Real.pi) * Real.exp (-(t ^ 2 / 2)) := by
  unfold stdGaussPdf
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.sqrt_div h2.le, Real.sqrt_mul h2.le]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2.le
  field_simp [hs2, hsp]
  nlinarith only [hsq]

lemma invMillsNorm_eq {s : ℝ} (hs : 0 ≤ s) :
    invMillsNorm s = Real.exp (-(s ^ 2 / 2)) / (2 * stdNormTail s) := by
  unfold invMillsNorm invMills
  rw [abs_of_nonneg hs]
  have ha0 : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hT : 0 < stdNormTail s := stdNormTail_pos s
  have h2 := stdGaussPdf_two_eq s
  have hpdf : stdGaussPdf s = (Real.sqrt (2 / Real.pi) * Real.exp (-(s ^ 2 / 2))) / 2 := by linarith
  rw [hpdf]
  field_simp [ha0.ne', hT.ne']

lemma invMillsNorm_pos (s : ℝ) : 0 < invMillsNorm s :=
  div_pos (invMills_pos s) (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos))

lemma log_invMillsNorm_eq (s : ℝ) :
    Real.log (invMillsNorm s) = Real.log (invMills s) - Real.log (Real.sqrt (2 / Real.pi)) := by
  unfold invMillsNorm
  exact Real.log_div (invMills_pos s).ne'
    (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)).ne'

lemma log_invMillsNorm_monoOn : MonotoneOn (fun s => Real.log (invMillsNorm s)) (Ici 0) := by
  have heq : (fun s => Real.log (invMillsNorm s)) =
      fun s => Real.log (invMills s) - Real.log (Real.sqrt (2 / Real.pi)) :=
    funext log_invMillsNorm_eq
  rw [heq]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => invMills s - s)
    (convex_Ici 0) ?_ ?_ ?_
  · intro s hs
    exact ((hasDerivWithinAt_log_invMills_Ici hs).sub_const _).continuousWithinAt
  · intro s hs
    have h0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    exact ((hasDerivWithinAt_log_invMills_Ici h0).sub_const _).mono interior_subset
  · intro s hs
    have h0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    linarith [self_lt_invMills h0]

private lemma exp_neg_half_sq_concave :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => Real.exp (-(t ^ 2 / 2))) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2))
  have hd1 : ∀ t : ℝ, HasDerivAt f (-t * f t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_; ring
    refine h1.exp.congr_deriv ?_; dsimp only [f]; ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x => -x * f x) ((t ^ 2 - 1) * f t) t := by
    intro t
    have h := (hasDerivAt_id t).neg.mul (hd1 t)
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hderiv_eq : deriv f = fun x => -x * f x := funext (fun x => (hd1 x).deriv)
  refine concaveOn_of_deriv2_nonpos' (convex_Icc 0 1)
    (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt)
    (by rw [hderiv_eq]; exact fun t _ => (hd2 t).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_)
  change deriv (deriv f) t ≤ 0
  rw [hderiv_eq, (hd2 t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht.2]) (Real.exp_pos _).le

private lemma exp_neg_half_sq_convex :
    ConvexOn ℝ (Ici (1 : ℝ)) (fun t => Real.exp (-(t ^ 2 / 2))) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2))
  have hd1 : ∀ t : ℝ, HasDerivAt f (-t * f t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_; ring
    refine h1.exp.congr_deriv ?_; dsimp only [f]; ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x => -x * f x) ((t ^ 2 - 1) * f t) t := by
    intro t
    have h := (hasDerivAt_id t).neg.mul (hd1 t)
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hderiv_eq : deriv f = fun x => -x * f x := funext (fun x => (hd1 x).deriv)
  refine convexOn_of_deriv2_nonneg' (convex_Ici 1)
    (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt)
    (by rw [hderiv_eq]; exact fun t _ => (hd2 t).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_)
  change 0 ≤ deriv (deriv f) t
  rw [hderiv_eq, (hd2 t).deriv]
  have ht1 : 1 ≤ t := ht
  exact mul_nonneg (by nlinarith) (Real.exp_pos _).le

private lemma hermite_hadamard_concave {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hc : ConcaveOn ℝ (Icc a b) f) :
    ((f a + f b) / 2) * (b - a) ≤ ∫ t in a..b, f t ∧
    ∫ t in a..b, f t ≤ f ((a + b) / 2) * (b - a) := by
  have hint_f : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hsym : ∫ t in a..b, f (a + b - t) = ∫ t in a..b, f t :=
    (intervalIntegral.integral_comp_sub_left f (a + b)).trans (by simp [add_sub_cancel_right, add_sub_cancel_left])
  have hcont_rev : ContinuousOn (fun t : ℝ => a + b - t) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn
  have hint_rev : IntervalIntegrable (fun t => f (a + b - t)) volume a b :=
    (hf.comp hcont_rev
      (fun t ht => ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)).intervalIntegrable_of_Icc hab
  have hmid : ∀ t ∈ Icc a b, (f t + f (a + b - t)) / 2 ≤ f ((a + b) / 2) := by
    intro t ht
    have hmem : a + b - t ∈ Icc a b := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have h1 := hc.2 ht hmem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (a + b - t) = (a + b) / 2 by ring] at h1
    linarith
  have htrap : ∀ t ∈ Icc a b,
      (f a + f b) / 2 ≤ (f t + f (a + b - t)) / 2 := by
    intro t ht
    by_cases heq : a = b
    · subst heq; have : t = a := le_antisymm ht.2 ht.1; subst this; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      set θ := (t - a) / (b - a)
      have hd : 0 < b - a := sub_pos.mpr hlt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hd.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith [ht.2]))
      have h1 := hc.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hθ1 hθ0 (by ring)
      have h2 := hc.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hθ0 hθ1 (by ring)
      simp only [smul_eq_mul] at h1 h2
      have hc1 : (1 - θ) * a + θ * b = t := by dsimp only [θ]; field_simp [hd.ne']; ring
      have hc2 : θ * a + (1 - θ) * b = a + b - t := by dsimp only [θ]; field_simp [hd.ne']; ring
      rw [hc1] at h1; rw [hc2] at h2
      linarith
  have havg : ∫ t in a..b, (f t + f (a + b - t)) / 2 = ∫ t in a..b, f t := by
    have : (fun t => (f t + f (a + b - t)) / 2) = fun t => (1 / 2 : ℝ) * (f t + f (a + b - t)) := by
      ext t; ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_f hint_rev, hsym]
    ring
  have hint_avg : IntervalIntegrable (fun t => (f t + f (a + b - t)) / 2) volume a b :=
    (hint_f.add hint_rev).div_const 2
  constructor
  · have hle := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_avg htrap
    rw [intervalIntegral.integral_const, smul_eq_mul, havg] at hle
    linarith
  · have hle := intervalIntegral.integral_mono_on hab hint_avg intervalIntegrable_const hmid
    rw [intervalIntegral.integral_const, smul_eq_mul, havg] at hle
    linarith

private lemma hermite_hadamard_convex {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hc : ConvexOn ℝ (Icc a b) f) :
    f ((a + b) / 2) * (b - a) ≤ ∫ t in a..b, f t ∧
    ∫ t in a..b, f t ≤ ((f a + f b) / 2) * (b - a) := by
  have hneg := hermite_hadamard_concave hab hf.neg hc.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hneg
  constructor <;> linarith [hneg.1, hneg.2]

theorem exp_neg_half_sq_tail_at_6 :
    (6 / 37 : ℝ) * Real.exp (-18) ≤ ∫ t in Ioi (6 : ℝ), Real.exp (-(t ^ 2 / 2)) ∧
    ∫ t in Ioi (6 : ℝ), Real.exp (-(t ^ 2 / 2)) ≤ (1 / 6 : ℝ) * Real.exp (-18) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Ioi 6) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn (s := Ioi 6)
    exact h.congr_fun (fun t _ => congrArg Real.exp (by ring)) measurableSet_Ioi
  have hbot : Filter.Tendsto (fun t : ℝ => -(t ^ 2 / 2)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp ((Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num))
  have hexp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hbot
  constructor
  · let F : ℝ → ℝ := fun t => -(t / (t ^ 2 + 1)) * Real.exp (-(t ^ 2 / 2))
    let F' : ℝ → ℝ := fun t => (1 - 2 / (t ^ 2 + 1) ^ 2) * Real.exp (-(t ^ 2 / 2))
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
      intro t
      have hd_pos : 0 < t ^ 2 + 1 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => -(x / (x ^ 2 + 1))) (-(1 - t ^ 2) / (t ^ 2 + 1) ^ 2) t := by
        have hq := (hasDerivAt_id t).div ((hasDerivAt_pow 2 t).add_const 1) hd_pos.ne'
        refine hq.neg.congr_deriv ?_; simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hd_pos.ne']; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (-t * Real.exp (-(t ^ 2 / 2))) t := by
        have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
          refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
        refine hp.exp.congr_deriv ?_; ring
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [F']; field_simp [hd_pos.ne']; ring
    have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hbd : ∀ᶠ t : ℝ in Filter.atTop, ‖F t‖ ≤ Real.exp (-(t ^ 2 / 2)) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
            abs_of_pos (div_pos (by linarith) (by positivity))]
        have hle1 : t / (t ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        exact mul_le_of_le_one_left (Real.exp_pos _).le hle1
      exact squeeze_zero_norm' hbd hexp0
    have hF'_le : ∀ t ∈ Ioi (6 : ℝ), F' t ≤ Real.exp (-(t ^ 2 / 2)) := by
      intro t _; dsimp only [F']
      have h1 : 1 - 2 / (t ^ 2 + 1) ^ 2 ≤ 1 := by
        have : 0 ≤ 2 / (t ^ 2 + 1) ^ 2 := by positivity
        linarith
      exact mul_le_of_le_one_left (Real.exp_pos _).le h1
    have hF'_int : IntegrableOn F' (Ioi 6) := by
      refine hint.mono' (by dsimp only [F']; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht6 : 6 < t := ht
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : 0 ≤ 1 - 2 / (t ^ 2 + 1) ^ 2 := by
        have : (2 : ℝ) ≤ (t ^ 2 + 1) ^ 2 := by nlinarith
        have : 2 / (t ^ 2 + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr this
        linarith
      rw [abs_of_nonneg h1]
      exact hF'_le t ht
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hF_deriv t) hF'_int hF_tend
    have hmono := setIntegral_mono_on hF'_int hint measurableSet_Ioi hF'_le
    dsimp only [F] at hI
    norm_num at hI
    linarith
  · have hint_t : IntegrableOn (fun t : ℝ => (t / 6) * Real.exp (-(t ^ 2 / 2))) (Ioi 6) := by
      have h := ((integrable_pow_mul_stdGaussPdf 1).const_mul (Real.sqrt (2 * Real.pi) / 6)).integrableOn (s := Ioi 6)
      refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
      unfold stdGaussPdf; simp only [pow_one]
      have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -(1 / 6 : ℝ) * Real.exp (-(x ^ 2 / 2)))
        ((t / 6) * Real.exp (-(t ^ 2 / 2))) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (-t * Real.exp (-(t ^ 2 / 2))) t := by
        have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t := by
          refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
        refine hp.exp.congr_deriv ?_; ring
      refine (h1.const_mul (-(1 / 6 : ℝ))).congr_deriv ?_; ring
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hint_t
      (by simpa using hexp0.const_mul (-(1 / 6 : ℝ)))
    have hmono := setIntegral_mono_on hint hint_t measurableSet_Ioi (fun t ht => by
      have ht6 : 6 < t := ht
      have : 1 ≤ t / 6 := by linarith
      exact le_mul_of_one_le_left (Real.exp_pos _).le this)
    norm_num at hI
    linarith


theorem b4CGrid_sound :
    ∀ r ∈ b4CGridTable, 0 < r.1 →
      -(r.2.2 : ℝ) / (b4GSc : ℝ) ≤ Real.log ((r.1 : ℝ) / 10000) / 2 ∧
      Real.log ((r.1 : ℝ) / 10000) / 2 ≤ -(r.2.1 : ℝ) / (b4GSc : ℝ) := by
  have hall : b4CheckCGridExp b4CGridTable = true := by
    unfold b4CheckCGridExp b4CGridTable
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨b4CGridExp_0, b4CGridExp_1⟩, b4CGridExp_2⟩, b4CGridExp_3⟩
  have hmax : b4CGridTable.all (fun r => decide (2 * r.2.2 ≤ 9600000000)) = true := by decide +kernel
  intro r hr hpos
  have hok := List.all_eq_true.mp hall r hr
  have hbd := of_decide_eq_true (List.all_eq_true.mp hmax r hr)
  have hne0 : (r.1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true] at hok
  obtain ⟨⟨hle, heHi⟩, heLo⟩ := hok
  have he1 := b4ExpPos8_sound (2 * r.2.1) (by omega)
  have he2 := b4ExpPos8_sound (2 * r.2.2) hbd
  have hG := b4GSc_pos
  have hrR : (0 : ℝ) < (r.1 : ℝ) := by exact_mod_cast hpos
  have h1R : ((b4ExpPos8 (2 * r.2.1)).2 : ℝ) * (r.1 : ℝ) ≤ 10000 * (b4GSc : ℝ) := by
    unfold b4GSc; exact_mod_cast heHi
  have h2R : 10000 * (b4GSc : ℝ) ≤ ((b4ExpPos8 (2 * r.2.2)).1 : ℝ) * (r.1 : ℝ) := by
    unfold b4GSc; exact_mod_cast heLo
  have hlog_inv : Real.log ((r.1 : ℝ) / 10000) = -Real.log (10000 / (r.1 : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  have hU : Real.exp ((2 * r.2.1 : Nat) / (b4GSc : ℝ)) ≤ 10000 / (r.1 : ℝ) := by
    refine he1.2.trans ?_
    rw [div_le_div_iff₀ hG hrR]; exact h1R
  have hL : 10000 / (r.1 : ℝ) ≤ Real.exp ((2 * r.2.2 : Nat) / (b4GSc : ℝ)) := by
    refine le_trans ?_ he2.1
    rw [div_le_div_iff₀ hrR hG]; exact h2R
  have hlogL : ((2 * r.2.1 : Nat) : ℝ) / (b4GSc : ℝ) ≤ Real.log (10000 / (r.1 : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; exact hU
  have hlogU : Real.log (10000 / (r.1 : ℝ)) ≤ ((2 * r.2.2 : Nat) : ℝ) / (b4GSc : ℝ) := by
    rw [Real.log_le_iff_le_exp (by positivity)]; exact hL
  push_cast at hlogL hlogU
  rw [hlog_inv]
  simp only [neg_div, mul_div_assoc] at hlogL hlogU ⊢
  constructor <;> linarith

private theorem b4KnotExp_all : b4CheckKnotExp b4KnotTable = true := by
  unfold b4CheckKnotExp b4KnotTable
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨b4KnotExp_0, b4KnotExp_1⟩, b4KnotExp_2⟩

private theorem b4MidExp_all : b4CheckMidExp b4MidExpTable = true := by
  unfold b4CheckMidExp b4MidExpTable
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨b4MidExp_0, b4MidExp_1⟩, b4MidExp_2⟩

private theorem b4KnotTable_split_100 :
    (b4KnotTable.zip b4KnotTable.tail).all (fun p => decide (p.2.1 ≤ 100 ∨ 100 ≤ p.1.1)) = true := by
  decide +kernel

private theorem b4KnotTable_max_g :
    b4KnotTable.all (fun k => decide (k.2.2.2.2 ≤ 9600000000)) = true := by
  decide +kernel

private theorem b4CheckKnotLogs_all :
    b4CheckKnotLogs b4KnotTable b4T2Bounds = true := by
  have hlen0 : b4KnotTable_0.length = 64 := by decide
  have hlen1 : b4KnotTable_1.length = 64 := by decide
  have hlenT : b4T2Bounds.length = b4KnotTable.length := by decide +kernel
  have hsplit : ∀ (xs ys : List (Nat × Nat × Nat × Nat × Nat)) (ts : List (Int × Int)),
      ts.length = xs.length + ys.length →
      b4CheckKnotLogs xs (ts.take xs.length) = true →
      b4CheckKnotLogs ys (ts.drop xs.length) = true →
      b4CheckKnotLogs (xs ++ ys) ts = true := by
    intro xs
    induction xs with
    | nil => intro ys ts _ _ h2; simpa using h2
    | cons x xs ih =>
      intro ys ts hlen h1 h2
      cases ts with
      | nil => simp at hlen; omega
      | cons t ts =>
        simp only [List.cons_append, b4CheckKnotLogs, List.take_succ_cons, List.drop_succ_cons,
          List.length_cons, Bool.and_eq_true] at h1 h2 hlen ⊢
        exact ⟨h1.1, ih ys ts (by omega) h1.2 h2⟩
  have hlen_all : b4KnotTable.length = 64 + (64 + b4KnotTable_2.length) := by
    unfold b4KnotTable; simp [List.length_append, hlen0, hlen1]
  have h12 : b4CheckKnotLogs (b4KnotTable_1 ++ b4KnotTable_2) (b4T2Bounds.drop 64) = true := by
    refine hsplit b4KnotTable_1 b4KnotTable_2 (b4T2Bounds.drop 64) ?_ ?_ ?_
    · rw [List.length_drop, hlenT, hlen_all, hlen1]; omega
    · simpa [hlen1] using b4CheckKnotLogs_1
    · simpa [hlen1, List.drop_drop] using b4CheckKnotLogs_2
  unfold b4KnotTable
  rw [List.append_assoc]
  refine hsplit b4KnotTable_0 (b4KnotTable_1 ++ b4KnotTable_2) b4T2Bounds ?_ ?_ h12
  · rw [hlenT, hlen_all, List.length_append, hlen0, hlen1]
  · simpa [hlen0] using b4CheckKnotLogs_0

lemma b4KnotExp_sound {k : Nat × Nat × Nat × Nat × Nat} (hk : k ∈ b4KnotTable) :
    (k.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(((k.1 : ℝ) / 100) ^ 2 / 2)) ∧
    Real.exp (-(((k.1 : ℝ) / 100) ^ 2 / 2)) ≤ (k.2.2.1 : ℝ) / (b4GSc : ℝ) := by
  have hok := List.all_eq_true.mp b4KnotExp_all k hk
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hok
  have hs := b4ExpNeg16_sound (k.1 * k.1) 20000 (by decide)
  have harg : -(((k.1 * k.1 : Nat) : ℝ) / ((20000 : Nat) : ℝ)) = -(((k.1 : ℝ) / 100) ^ 2 / 2) := by
    push_cast; ring
  rw [harg] at hs
  rw [hok.1, hok.2]; exact hs

lemma b4MidExp_sound {m : Nat × Nat × Nat} (hm : m ∈ b4MidExpTable) :
    (m.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(((m.1 : ℝ) / 200) ^ 2 / 2)) ∧
    Real.exp (-(((m.1 : ℝ) / 200) ^ 2 / 2)) ≤ (m.2.2 : ℝ) / (b4GSc : ℝ) := by
  have hok := List.all_eq_true.mp b4MidExp_all m hm
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hok
  have hs := b4ExpNeg16_sound (m.1 * m.1) 80000 (by decide)
  have harg : -(((m.1 * m.1 : Nat) : ℝ) / ((80000 : Nat) : ℝ)) = -(((m.1 : ℝ) / 200) ^ 2 / 2) := by
    push_cast; ring
  rw [harg] at hs
  rw [hok.1, hok.2]; exact hs

private lemma b4SegIntLoop_length :
    ∀ (k0 : Nat × Nat × Nat × Nat × Nat) (ks : List (Nat × Nat × Nat × Nat × Nat)) (ms : List (Nat × Nat × Nat)),
      b4CheckMidMatchAux k0.1 ks ms = true → (b4SegIntLoop k0 ks ms).length = ks.length := by
  intro k0 ks
  induction ks generalizing k0 with
  | nil => intro ms _; cases ms <;> simp [b4SegIntLoop]
  | cons k1 krest ih =>
    intro ms hmatch
    cases ms with
    | nil => simp [b4CheckMidMatchAux] at hmatch
    | cons m mrest =>
      simp only [b4CheckMidMatchAux, Bool.and_eq_true] at hmatch
      unfold b4SegIntLoop; dsimp only; rw [List.length_cons, ih k1 mrest hmatch.2]; rfl

private lemma b4SegIntLoop_sound :
    ∀ (k0 : Nat × Nat × Nat × Nat × Nat) (ks : List (Nat × Nat × Nat × Nat × Nat)) (ms : List (Nat × Nat × Nat)),
      k0 ∈ b4KnotTable → (∀ k ∈ ks, k ∈ b4KnotTable) → (∀ m ∈ ms, m ∈ b4MidExpTable) →
      (hmatch : b4CheckMidMatchAux k0.1 ks ms = true) →
      ((k0 :: ks).zip ks).all (fun p => decide (p.2.1 ≤ 100 ∨ 100 ≤ p.1.1)) = true →
      ∀ (i : Nat) (hi : i < ks.length),
        let prev := if i = 0 then k0 else ks[i - 1]'(by omega)
        let cur := ks[i]'hi
        let iv := (b4SegIntLoop k0 ks ms)[i]'(by rw [b4SegIntLoop_length k0 ks ms hmatch]; exact hi)
        (iv.1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in ((prev.1 : ℝ) / 100)..((cur.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ∧
        ∫ t in ((prev.1 : ℝ) / 100)..((cur.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ≤ (iv.2 : ℝ) / (b4GSc : ℝ) := by
  intro k0 ks
  induction ks generalizing k0 with
  | nil =>
    intro ms _ _ _ _ _ i hi; simp at hi
  | cons k1 krest ih =>
    intro ms hk0 hks hms hmatch hsplit
    cases ms with
    | nil => simp [b4CheckMidMatchAux] at hmatch
    | cons m mrest =>
      have hmatch0 := hmatch
      simp only [b4CheckMidMatchAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch0
      obtain ⟨⟨hlt, hmeq⟩, hmatch_rest⟩ := hmatch0
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsplit
      obtain ⟨hsp0, hsp_rest⟩ := hsplit
      have hrec := ih k1 mrest (hks k1 (List.mem_cons_self ..))
        (fun k hk => hks k (List.mem_cons_of_mem _ hk))
        (fun x hx => hms x (List.mem_cons_of_mem _ hx)) hmatch_rest hsp_rest
      intro i hi
      cases i with
      | zero =>
        simp only [↓reduceIte, List.getElem_cons_zero, b4SegIntLoop]
        have ha : (0 : ℝ) ≤ (k0.1 : ℝ) / 100 := by positivity
        have hab : (k0.1 : ℝ) / 100 ≤ (k1.1 : ℝ) / 100 := by
          have : (k0.1 : ℝ) ≤ (k1.1 : ℝ) := by exact_mod_cast hlt.le
          linarith
        have hmid_eq : ((k0.1 : ℝ) / 100 + (k1.1 : ℝ) / 100) / 2 = (m.1 : ℝ) / 200 := by
          have : (m.1 : ℝ) = (k0.1 : ℝ) + (k1.1 : ℝ) := by exact_mod_cast hmeq
          linarith
        have hdh : (k1.1 : ℝ) / 100 - (k0.1 : ℝ) / 100 = (((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100 := by
          push_cast; ring
        have hdh_nn : 0 ≤ (((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) := by
          have : (k0.1 : Int) ≤ (k1.1 : Int) := by omega
          exact_mod_cast Int.sub_nonneg.mpr this
        have he0 := b4KnotExp_sound hk0
        have he1 := b4KnotExp_sound (hks k1 (List.mem_cons_self ..))
        have hem := b4MidExp_sound (hms m (List.mem_cons_self ..))
        have hG := b4GSc_pos
        have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Icc ((k0.1 : ℝ) / 100) ((k1.1 : ℝ) / 100)) :=
          (Real.continuous_exp.comp (by fun_prop)).continuousOn
        split_ifs with h100
        · have hb1 : (k1.1 : ℝ) / 100 ≤ 1 := by
            have : (k1.1 : ℝ) ≤ 100 := by exact_mod_cast h100
            linarith
          have hh := hermite_hadamard_concave hab hcont
            (exp_neg_half_sq_concave.subset (Icc_subset_Icc ha hb1) (convex_Icc _ _))
          rw [hmid_eq, hdh] at hh
          constructor
          · have h1 := b4Fdiv_le (((k0.2.1 : Int) + (k1.2.1 : Int)) * ((k1.1 : Int) - (k0.1 : Int))) 200 (by decide)
            have h2 : (b4Fdiv (((k0.2.1 : Int) + (k1.2.1 : Int)) * ((k1.1 : Int) - (k0.1 : Int))) 200 : ℝ) / (b4GSc : ℝ) ≤
                (((k0.2.1 : ℝ) / (b4GSc : ℝ) + (k1.2.1 : ℝ) / (b4GSc : ℝ)) / 2) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) := by
              rw [show (((k0.2.1 : ℝ) / (b4GSc : ℝ) + (k1.2.1 : ℝ) / (b4GSc : ℝ)) / 2) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) =
                ((((k0.2.1 : Int) + (k1.2.1 : Int)) * ((k1.1 : Int) - (k0.1 : Int)) : Int) : ℝ) / (200 * (b4GSc : ℝ)) by push_cast; ring]
              rw [div_le_div_iff₀ hG (by positivity)]
              have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 200)).mp h1
              nlinarith only [hG, this]
            exact h2.trans ((mul_le_mul_of_nonneg_right (by linarith [he0.1, he1.1]) (by positivity)).trans hh.1)
          · have h1 := le_b4Cdiv ((m.2.2 : Int) * ((k1.1 : Int) - (k0.1 : Int))) 100 (by decide)
            have h2 : ((m.2.2 : ℝ) / (b4GSc : ℝ)) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) ≤
                (b4Cdiv ((m.2.2 : Int) * ((k1.1 : Int) - (k0.1 : Int))) 100 : ℝ) / (b4GSc : ℝ) := by
              rw [show ((m.2.2 : ℝ) / (b4GSc : ℝ)) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) =
                (((m.2.2 : Int) * ((k1.1 : Int) - (k0.1 : Int)) : Int) : ℝ) / (100 * (b4GSc : ℝ)) by push_cast; ring]
              rw [div_le_div_iff₀ (by positivity) hG]
              have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mp h1
              nlinarith only [hG, this]
            exact hh.2.trans ((mul_le_mul_of_nonneg_right hem.2 (by positivity)).trans h2)
        · have ha1 : 1 ≤ (k0.1 : ℝ) / 100 := by
            have : 100 ≤ k0.1 := hsp0.resolve_left h100
            have : (100 : ℝ) ≤ (k0.1 : ℝ) := by exact_mod_cast this
            linarith
          have hh := hermite_hadamard_convex hab hcont
            (exp_neg_half_sq_convex.subset (fun t ht => ha1.trans ht.1) (convex_Icc _ _))
          rw [hmid_eq, hdh] at hh
          constructor
          · have h1 := b4Fdiv_le ((m.2.1 : Int) * ((k1.1 : Int) - (k0.1 : Int))) 100 (by decide)
            have h2 : (b4Fdiv ((m.2.1 : Int) * ((k1.1 : Int) - (k0.1 : Int))) 100 : ℝ) / (b4GSc : ℝ) ≤
                ((m.2.1 : ℝ) / (b4GSc : ℝ)) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) := by
              rw [show ((m.2.1 : ℝ) / (b4GSc : ℝ)) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) =
                (((m.2.1 : Int) * ((k1.1 : Int) - (k0.1 : Int)) : Int) : ℝ) / (100 * (b4GSc : ℝ)) by push_cast; ring]
              rw [div_le_div_iff₀ hG (by positivity)]
              have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mp h1
              nlinarith only [hG, this]
            exact h2.trans ((mul_le_mul_of_nonneg_right hem.1 (by positivity)).trans hh.1)
          · have h1 := le_b4Cdiv (((k0.2.2.1 : Int) + (k1.2.2.1 : Int)) * ((k1.1 : Int) - (k0.1 : Int))) 200 (by decide)
            have h2 : (((k0.2.2.1 : ℝ) / (b4GSc : ℝ) + (k1.2.2.1 : ℝ) / (b4GSc : ℝ)) / 2) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) ≤
                (b4Cdiv (((k0.2.2.1 : Int) + (k1.2.2.1 : Int)) * ((k1.1 : Int) - (k0.1 : Int))) 200 : ℝ) / (b4GSc : ℝ) := by
              rw [show (((k0.2.2.1 : ℝ) / (b4GSc : ℝ) + (k1.2.2.1 : ℝ) / (b4GSc : ℝ)) / 2) * ((((k1.1 : Int) - (k0.1 : Int) : Int) : ℝ) / 100) =
                ((((k0.2.2.1 : Int) + (k1.2.2.1 : Int)) * ((k1.1 : Int) - (k0.1 : Int)) : Int) : ℝ) / (200 * (b4GSc : ℝ)) by push_cast; ring]
              rw [div_le_div_iff₀ (by positivity) hG]
              have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 200)).mp h1
              nlinarith only [hG, this]
            exact hh.2.trans ((mul_le_mul_of_nonneg_right (by linarith [he0.2, he1.2]) (by positivity)).trans h2)
      | succ j =>
        cases j with
        | zero => simpa [b4SegIntLoop] using hrec 0 (by simp at hi; omega)
        | succ j' => simpa [b4SegIntLoop] using hrec (j' + 1) (by simp at hi; omega)

private lemma integral_exp_Ioi_split {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ioi a, Real.exp (-(t ^ 2 / 2)) =
      (∫ t in a..b, Real.exp (-(t ^ 2 / 2))) + ∫ t in Ioi b, Real.exp (-(t ^ 2 / 2)) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall (fun t => congrArg Real.exp (by ring)))
  rw [intervalIntegral.integral_of_le hab,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Ioc_union_Ioi_eq_Ioi hab]

private lemma two_stdNormTail_eq_mul_integral (s : ℝ) :
    2 * stdNormTail s = Real.sqrt (2 / Real.pi) * ∫ t in Ioi s, Real.exp (-(t ^ 2 / 2)) := by
  unfold stdNormTail
  rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => stdGaussPdf_two_eq t)

private lemma b4TailFwdAux_length : ∀ (tL tH : Int) (ivs : List (Int × Int)),
    (b4TailFwdAux tL tH ivs).length = ivs.length + 1 := by
  intro tL tH ivs
  induction ivs generalizing tL tH with
  | nil => simp [b4TailFwdAux]
  | cons iv irest ih =>
    unfold b4TailFwdAux; dsimp only; rw [List.length_cons, ih]; rfl

private lemma b4TailBackAux_length : ∀ (ivs : List (Int × Int)),
    (b4TailBackAux ivs).length = ivs.length + 1 := by
  intro ivs
  induction ivs with
  | nil => simp [b4TailBackAux]
  | cons iv irest ih =>
    unfold b4TailBackAux; dsimp only; rw [List.length_cons, ih]; rfl

private lemma b4TailFwdAux_sound :
    ∀ (ks : List (Nat × Nat × Nat × Nat × Nat)) (ivs : List (Int × Int)) (tL tH : Int)
      (hlen : ks.length = ivs.length + 1),
      (∀ (i : Nat) (hi : i < ivs.length),
        let a := ((ks[i]'(by omega)).1 : ℝ) / 100
        let b := ((ks[i + 1]'(by omega)).1 : ℝ) / 100
        a ≤ b ∧ (ivs[i].1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in a..b, Real.exp (-(t ^ 2 / 2)) ∧
        ∫ t in a..b, Real.exp (-(t ^ 2 / 2)) ≤ (ivs[i].2 : ℝ) / (b4GSc : ℝ)) →
      (tL : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail (((ks[0]'(by omega)).1 : ℝ) / 100) →
      2 * stdNormTail (((ks[0]'(by omega)).1 : ℝ) / 100) ≤ (tH : ℝ) / (b4GSc : ℝ) →
      ∀ (i : Nat) (hi : i < ks.length),
        let r := (b4TailFwdAux tL tH ivs)[i]'(by rw [b4TailFwdAux_length, ← hlen]; exact hi)
        (r.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail (((ks[i]'hi).1 : ℝ) / 100) ∧
        2 * stdNormTail (((ks[i]'hi).1 : ℝ) / 100) ≤ (r.2 : ℝ) / (b4GSc : ℝ) := by
  intro ks ivs
  induction ivs generalizing ks with
  | nil =>
    intro tL tH hlen _ hL hH i hi
    cases ks with
    | nil => simp at hlen
    | cons k0 rest =>
      have hr : rest = [] := by simpa using hlen
      subst hr
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa [b4TailFwdAux] using ⟨hL, hH⟩
  | cons iv irest ih =>
    intro tL tH hlen hiv hL hH
    cases ks with
    | nil => simp at hlen
    | cons k0 krest =>
      cases krest with
      | nil => simp at hlen
      | cons k1 krest' =>
        have hiv0 := hiv 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiv0 hL hH
        have ha0 := b4A0_sound
        have hG := b4GSc_pos
        have hGi : (0 : Int) < b4GSc := by decide
        have hint_nn : 0 ≤ ∫ t in ((k0.1 : ℝ) / 100)..((k1.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) :=
          intervalIntegral.integral_nonneg hiv0.1 (fun _ _ => (Real.exp_pos _).le)
        have hstep := two_stdNormTail_eq_mul_integral ((k0.1 : ℝ) / 100)
        have hstep1 := two_stdNormTail_eq_mul_integral ((k1.1 : ℝ) / 100)
        have hdiff : 2 * stdNormTail ((k1.1 : ℝ) / 100) =
            2 * stdNormTail ((k0.1 : ℝ) / 100) -
              Real.sqrt (2 / Real.pi) * ∫ t in ((k0.1 : ℝ) / 100)..((k1.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) := by
          rw [hstep, hstep1, integral_exp_Ioi_split hiv0.1]; ring
        have hpL : (b4Fdiv (b4A0Lo * iv.1) b4GSc : ℝ) / (b4GSc : ℝ) ≤
            Real.sqrt (2 / Real.pi) * ∫ t in ((k0.1 : ℝ) / 100)..((k1.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) := by
          have h1 := b4MulIvLo_sound b4A0Lo iv.1 iv.2 hiv0.2.1 hiv0.2.2
          have hpos : (0 : Int) ≤ b4A0Lo := by decide
          unfold b4MulIvLo at h1; simp only [hpos, ↓reduceIte] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right ha0.1 hint_nn)
        have hpH : Real.sqrt (2 / Real.pi) * ∫ t in ((k0.1 : ℝ) / 100)..((k1.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ≤
            (b4Cdiv (b4A0Hi * iv.2) b4GSc : ℝ) / (b4GSc : ℝ) := by
          have h1 := b4MulIvHi_sound b4A0Hi iv.1 iv.2 hiv0.2.1 hiv0.2.2
          have hpos : (0 : Int) ≤ b4A0Hi := by decide
          unfold b4MulIvHi at h1; simp only [hpos, ↓reduceIte] at h1
          exact (mul_le_mul_of_nonneg_right ha0.2 hint_nn).trans h1
        have hL1 : ((max 0 (tL - b4Cdiv (b4A0Hi * iv.2) b4GSc) : Int) : ℝ) / (b4GSc : ℝ) ≤
            2 * stdNormTail ((k1.1 : ℝ) / 100) := by
          rw [Int.cast_max, Int.cast_zero, Int.cast_sub, ← max_div_div_right hG.le, zero_div, sub_div]
          exact max_le (mul_nonneg (by norm_num) (stdNormTail_pos _).le) (by linarith)
        have hH1 : 2 * stdNormTail ((k1.1 : ℝ) / 100) ≤
            ((tH - b4Fdiv (b4A0Lo * iv.1) b4GSc : Int) : ℝ) / (b4GSc : ℝ) := by
          rw [Int.cast_sub, sub_div]; linarith
        have hrec := ih (k1 :: krest') (max 0 (tL - b4Cdiv (b4A0Hi * iv.2) b4GSc))
          (tH - b4Fdiv (b4A0Lo * iv.1) b4GSc) (by simp at hlen ⊢; omega)
          (fun i hi => by
            have h := hiv (i + 1) (by simp; omega)
            dsimp only at h ⊢
            simp only [List.getElem_cons_succ] at h ⊢
            exact h) hL1 hH1
        intro i hi
        cases i with
        | zero => simpa [b4TailFwdAux] using ⟨hL, hH⟩
        | succ j => simpa [b4TailFwdAux] using hrec j (by simp at hi ⊢; omega)

private lemma b4TailBackAux_sound :
    ∀ (ks : List (Nat × Nat × Nat × Nat × Nat)) (ivs : List (Int × Int))
      (hlen : ks.length = ivs.length + 1),
      (ks.getLastD (0, 0, 0, 0, 0)).1 = 600 →
      (∀ (i : Nat) (hi : i < ivs.length),
        let a := ((ks[i]'(by omega)).1 : ℝ) / 100
        let b := ((ks[i + 1]'(by omega)).1 : ℝ) / 100
        a ≤ b ∧ (ivs[i].1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in a..b, Real.exp (-(t ^ 2 / 2)) ∧
        ∫ t in a..b, Real.exp (-(t ^ 2 / 2)) ≤ (ivs[i].2 : ℝ) / (b4GSc : ℝ)) →
      ∀ (i : Nat) (hi : i < ks.length),
        let r := (b4TailBackAux ivs)[i]'(by rw [b4TailBackAux_length, ← hlen]; exact hi)
        (r.1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in Ioi (((ks[i]'hi).1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ∧
        ∫ t in Ioi (((ks[i]'hi).1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ≤ (r.2 : ℝ) / (b4GSc : ℝ) := by
  intro ks ivs
  induction ivs generalizing ks with
  | nil =>
    intro hlen hlast _ i hi
    cases ks with
    | nil => simp at hlen
    | cons k0 rest =>
      have hr : rest = [] := by simpa using hlen
      subst hr
      have hk600 : k0.1 = 600 := by simpa using hlast
      have h6 : (k0.1 : ℝ) / 100 = 6 := by rw [hk600]; norm_num
      have he6 := b4KnotExp_sound (k := (600, 15, 16, 1609437910, 2772588725)) (by decide +kernel)
      have h15 : (15 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-18) := by
        convert he6.1 using 2; norm_num
      have h16 : Real.exp (-18) ≤ (16 : ℝ) / (b4GSc : ℝ) := by
        convert he6.2 using 2; norm_num
      have ht6 := exp_neg_half_sq_tail_at_6
      have hG := b4GSc_pos
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero, h6, b4TailBackAux]
      constructor
      · have h1 := b4Fdiv_le (6 * (15 : Int)) 37 (by decide)
        have h2 : (b4Fdiv (6 * (15 : Int)) 37 : ℝ) / (b4GSc : ℝ) ≤ (6 / 37 : ℝ) * ((15 : ℝ) / (b4GSc : ℝ)) := by
          rw [show (6 / 37 : ℝ) * ((15 : ℝ) / (b4GSc : ℝ)) = ((6 * (15 : Int) : Int) : ℝ) / (37 * (b4GSc : ℝ)) by push_cast; ring]
          rw [div_le_div_iff₀ hG (by positivity)]
          have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 37)).mp h1
          nlinarith only [hG, this]
        exact h2.trans ((mul_le_mul_of_nonneg_left h15 (by norm_num)).trans ht6.1)
      · have h1 := le_b4Cdiv (16 : Int) 6 (by decide)
        have h2 : (1 / 6 : ℝ) * ((16 : ℝ) / (b4GSc : ℝ)) ≤ (b4Cdiv (16 : Int) 6 : ℝ) / (b4GSc : ℝ) := by
          rw [show (1 / 6 : ℝ) * ((16 : ℝ) / (b4GSc : ℝ)) = ((16 : Int) : ℝ) / (6 * (b4GSc : ℝ)) by push_cast; ring]
          rw [div_le_div_iff₀ (by positivity) hG]
          have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h1
          nlinarith only [hG, this]
        exact ht6.2.trans ((mul_le_mul_of_nonneg_left h16 (by norm_num)).trans h2)
  | cons iv irest ih =>
    intro hlen hlast hiv
    cases ks with
    | nil => simp at hlen
    | cons k0 krest =>
      cases krest with
      | nil => simp at hlen
      | cons k1 krest' =>
        have hlast' : ((k1 :: krest').getLastD (0, 0, 0, 0, 0)).1 = 600 := by
          simpa [List.getLastD_cons] using hlast
        have hrec := ih (k1 :: krest') (by simp at hlen ⊢; omega) hlast'
          (fun i hi => by
            have h := hiv (i + 1) (by simp; omega)
            dsimp only at h ⊢
            simp only [List.getElem_cons_succ] at h ⊢
            exact h)
        have hiv0 := hiv 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiv0
        have hlen_b : (b4TailBackAux irest).length = irest.length + 1 := b4TailBackAux_length irest
        have hhead_eq : ∀ (xs : List (Int × Int)) (hx : 0 < xs.length), xs.headD (0, 0) = xs[0]'hx := by
          intro xs hx; cases xs with | nil => simp at hx | cons hd tl => rfl
        have hhead : (b4TailBackAux irest).headD (0, 0) = (b4TailBackAux irest)[0]'(by omega) :=
          hhead_eq (b4TailBackAux irest) (by omega)
        have h1 := hrec 0 (by simp)
        simp only [List.getElem_cons_zero] at h1
        intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, b4TailBackAux, hhead]
          rw [integral_exp_Ioi_split hiv0.1]
          rw [Int.cast_add, Int.cast_add, add_div, add_div]
          exact ⟨by linarith [h1.1, hiv0.2.1], by linarith [h1.2, hiv0.2.2]⟩
        | succ j =>
          simpa [b4TailBackAux] using hrec j (by simp at hi ⊢; omega)

theorem b4T2Bounds_length : b4T2Bounds.length = b4KnotTable.length := by decide +kernel

theorem b4T2Bounds_sound :
    ∀ (i : Nat) (hi : i < b4KnotTable.length),
      let t := b4T2Bounds[i]'(by rw [b4T2Bounds_length]; exact hi)
      (t.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail (((b4KnotTable[i]'hi).1 : ℝ) / 100) ∧
      2 * stdNormTail (((b4KnotTable[i]'hi).1 : ℝ) / 100) ≤ (t.2 : ℝ) / (b4GSc : ℝ) := by
  have hmatch := b4MidMatch_ok
  have hne_kt : b4KnotTable ≠ [] := by intro h; simp [h, b4CheckMidMatch] at hmatch
  obtain ⟨k0, krest, hkt⟩ := List.exists_cons_of_ne_nil hne_kt
  · rw [hkt] at hmatch
    simp only [b4CheckMidMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
    have hsplit : ((k0 :: krest).zip krest).all (fun p => decide (p.2.1 ≤ 100 ∨ 100 ≤ p.1.1)) = true := by
      have := b4KnotTable_split_100
      simpa [hkt] using this
    have hseg_len : (b4SegIntLoop k0 krest b4MidExpTable).length = krest.length :=
      b4SegIntLoop_length k0 krest b4MidExpTable hmatch.2
    have hseg := b4SegIntLoop_sound k0 krest b4MidExpTable
      (by rw [hkt]; exact List.mem_cons_self ..)
      (fun k hk => by rw [hkt]; exact List.mem_cons_of_mem _ hk)
      (fun m hm => hm) hmatch.2 hsplit
    have hivs_eq : b4SegIntAux b4KnotTable b4MidExpTable = b4SegIntLoop k0 krest b4MidExpTable := by
      rw [hkt]; rfl
    have hmono_k : ∀ (i : Nat) (hi : i < krest.length),
        (((k0 :: krest)[i]'(by simp; omega)).1 : ℝ) / 100 ≤ (((k0 :: krest)[i + 1]'(by simp; omega)).1 : ℝ) / 100 := by
      have haux : ∀ (p : Nat) (ks : List (Nat × Nat × Nat × Nat × Nat)) (ms : List (Nat × Nat × Nat)),
          b4CheckMidMatchAux p ks ms = true →
          ∀ (j : Nat) (hj : j < ks.length),
            (if h : j = 0 then p else (ks[j - 1]'(by omega)).1) < (ks[j]'hj).1 := by
        intro p ks
        induction ks generalizing p with
        | nil => intro ms _ j hj; simp at hj
        | cons a rest ih =>
          intro ms hm j hj
          cases ms with
          | nil => simp [b4CheckMidMatchAux] at hm
          | cons _ mrest =>
            simp only [b4CheckMidMatchAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
            cases j with
            | zero => simpa using hm.1.1
            | succ j' =>
              cases j' with
              | zero => simpa using ih a.1 mrest hm.2 0 (by simp at hj; omega)
              | succ j'' => simpa using ih a.1 mrest hm.2 (j'' + 1) (by simp at hj; omega)
      intro i hi
      have hlt := haux k0.1 krest b4MidExpTable hmatch.2 i hi
      cases i with
      | zero =>
        simp only [↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢
        have : (k0.1 : ℝ) ≤ (krest[0].1 : ℝ) := by exact_mod_cast hlt.le
        linarith
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ] at hlt ⊢
        have : (krest[j].1 : ℝ) ≤ (krest[j + 1].1 : ℝ) := by exact_mod_cast hlt.le
        linarith
    have hiv_prop : ∀ (i : Nat) (hi : i < (b4SegIntLoop k0 krest b4MidExpTable).length),
        let a := (((k0 :: krest)[i]'(by simp; omega)).1 : ℝ) / 100
        let b := (((k0 :: krest)[i + 1]'(by simp; omega)).1 : ℝ) / 100
        a ≤ b ∧
        ((b4SegIntLoop k0 krest b4MidExpTable)[i].1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in a..b, Real.exp (-(t ^ 2 / 2)) ∧
        ∫ t in a..b, Real.exp (-(t ^ 2 / 2)) ≤ ((b4SegIntLoop k0 krest b4MidExpTable)[i].2 : ℝ) / (b4GSc : ℝ) := by
      intro i hi
      have hi' : i < krest.length := by omega
      have hs := hseg i hi'
      refine ⟨hmono_k i hi', ?_⟩
      cases i with
      | zero => simpa using hs
      | succ j => simpa using hs
    have h0_tail : 2 * stdNormTail ((k0.1 : ℝ) / 100) = 1 := by
      rw [hmatch.1]; norm_num [stdNormTail_zero]
    have hG := b4GSc_pos
    have hfwd := b4TailFwdAux_sound (k0 :: krest) (b4SegIntLoop k0 krest b4MidExpTable) b4GSc b4GSc
      (by simp [hseg_len]) hiv_prop (by simp [h0_tail, div_self hG.ne']) (by simp [h0_tail, div_self hG.ne'])
    have hlast : ((k0 :: krest).getLastD (0, 0, 0, 0, 0)).1 = 600 := by
      rw [← hkt]; decide +kernel
    have hback := b4TailBackAux_sound (k0 :: krest) (b4SegIntLoop k0 krest b4MidExpTable)
      (by simp [hseg_len]) hlast hiv_prop
    have hzip_len : ∀ (fs bs : List (Int × Int)) (n : Nat),
        fs.length = n → bs.length = n → (b4ZipT2 fs bs).length = n := by
      intro fs
      induction fs with
      | nil => intro bs n hf hb; cases bs <;> simp [b4ZipT2] at hf hb ⊢ <;> omega
      | cons f fs ih =>
        intro bs n hf hb
        cases bs with
        | nil => simp at hf hb; omega
        | cons b bs =>
          cases n with
          | zero => simp at hf
          | succ n => simp [b4ZipT2, ih bs n (by simp at hf; omega) (by simp at hb; omega)]
    have hzip : ∀ (fs bs : List (Int × Int)) (n : Nat)
        (hf : fs.length = n) (hb : bs.length = n) (i : Nat) (hi : i < n),
          (b4ZipT2 fs bs)[i]'(by rw [hzip_len fs bs n hf hb]; exact hi) =
            (max (fs[i]'(by omega)).1 (b4Fdiv (b4A0Lo * (bs[i]'(by omega)).1) b4GSc),
             min (fs[i]'(by omega)).2 (b4Cdiv (b4A0Hi * (bs[i]'(by omega)).2) b4GSc)) := by
      intro fs
      induction fs with
      | nil => intro bs n hf _ i hi; simp at hf; omega
      | cons f fs ih =>
        intro bs n hf hb i hi
        cases bs with
        | nil => simp at hf hb; omega
        | cons b bs =>
          cases n with
          | zero => simp at hf
          | succ n =>
            cases i with
            | zero => simp [b4ZipT2]
            | succ j => simpa [b4ZipT2] using ih bs n (by simp at hf; omega) (by simp at hb; omega) j (by omega)
    set ivs := b4SegIntLoop k0 krest b4MidExpTable
    set fwd := b4TailFwdAux b4GSc b4GSc ivs
    set bck := b4TailBackAux ivs
    have hfwd_len : fwd.length = (k0 :: krest).length := by
      dsimp only [fwd]; rw [b4TailFwdAux_length, hseg_len]; simp
    have hbck_len : bck.length = (k0 :: krest).length := by
      dsimp only [bck]; rw [b4TailBackAux_length, hseg_len]; simp
    have ht2_eq : b4T2Bounds = b4ZipT2 fwd bck := by
      unfold b4T2Bounds; rw [hivs_eq]
    intro i hi
    have hi' : i < (k0 :: krest).length := by rwa [← hkt]
    have hze := hzip fwd bck (k0 :: krest).length hfwd_len hbck_len i hi'
    have hf := hfwd i hi'
    have hb := hback i hi'
    have ha0 := b4A0_sound
    have hint_nn : 0 ≤ ∫ t in Ioi ((((k0 :: krest)[i]'hi').1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) :=
      setIntegral_nonneg measurableSet_Ioi (fun _ _ => (Real.exp_pos _).le)
    have hmul_eq := two_stdNormTail_eq_mul_integral ((((k0 :: krest)[i]'hi').1 : ℝ) / 100)
    have hbL : (b4Fdiv (b4A0Lo * (bck[i]'(by omega)).1) b4GSc : ℝ) / (b4GSc : ℝ) ≤
        2 * stdNormTail ((((k0 :: krest)[i]'hi').1 : ℝ) / 100) := by
      have h1 := b4MulIvLo_sound b4A0Lo _ _ hb.1 hb.2
      have hpos : (0 : Int) ≤ b4A0Lo := by decide
      unfold b4MulIvLo at h1; simp only [hpos, ↓reduceIte] at h1
      rw [hmul_eq]; exact h1.trans (mul_le_mul_of_nonneg_right ha0.1 hint_nn)
    have hbH : 2 * stdNormTail ((((k0 :: krest)[i]'hi').1 : ℝ) / 100) ≤
        (b4Cdiv (b4A0Hi * (bck[i]'(by omega)).2) b4GSc : ℝ) / (b4GSc : ℝ) := by
      have h1 := b4MulIvHi_sound b4A0Hi _ _ hb.1 hb.2
      have hpos : (0 : Int) ≤ b4A0Hi := by decide
      unfold b4MulIvHi at h1; simp only [hpos, ↓reduceIte] at h1
      rw [hmul_eq]; exact (mul_le_mul_of_nonneg_right ha0.2 hint_nn).trans h1
    have hget : b4T2Bounds[i]'(by rw [b4T2Bounds_length]; exact hi) =
        (max (fwd[i]'(by omega)).1 (b4Fdiv (b4A0Lo * (bck[i]'(by omega)).1) b4GSc),
         min (fwd[i]'(by omega)).2 (b4Cdiv (b4A0Hi * (bck[i]'(by omega)).2) b4GSc)) := by
      simpa [ht2_eq] using hze
    have hget_eq : ∀ {α : Type} {l₁ l₂ : List α} (heq : l₁ = l₂) (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i]'h1 = l₂[i]'h2 := by intro α l₁ l₂ heq i h1 h2; subst heq; rfl
    have hki_eq : (b4KnotTable[i]'hi).1 = ((k0 :: krest)[i]'hi').1 :=
      congrArg Prod.fst (hget_eq hkt i hi hi')
    rw [hget, hki_eq]
    dsimp only
    rw [Int.cast_max, Int.cast_min, ← max_div_div_right hG.le, ← min_div_div_right hG.le]
    exact ⟨max_le hf.1 hbL, le_min hf.2 hbH⟩

private lemma b4CheckKnotLogs_length :
    ∀ (ks : List (Nat × Nat × Nat × Nat × Nat)) (ts : List (Int × Int)),
      b4CheckKnotLogs ks ts = true → ks.length = ts.length := by
  intro ks
  induction ks with
  | nil => intro ts hok; cases ts with | nil => rfl | cons _ _ => simp [b4CheckKnotLogs] at hok
  | cons k ks ih =>
    intro ts hok
    cases ts with
    | nil => simp [b4CheckKnotLogs] at hok
    | cons t ts =>
      simp only [b4CheckKnotLogs, Bool.and_eq_true] at hok
      simp [ih ts hok.2]

theorem b4KnotLogs_sound :
    ∀ (i : Nat) (hi : i < b4KnotTable.length),
      let k := b4KnotTable[i]'hi
      let t := b4T2Bounds[i]'(by rw [b4T2Bounds_length]; exact hi)
      0 < t.1 ∧ t.1 ≤ t.2 ∧
      (k.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ∧
      Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ≤ (k.2.2.2.2 : ℝ) / (b4GSc : ℝ) := by
  have haux : ∀ (ks : List (Nat × Nat × Nat × Nat × Nat)) (ts : List (Int × Int))
      (hok : b4CheckKnotLogs ks ts = true),
      (∀ k ∈ ks, k ∈ b4KnotTable) →
      ∀ (i : Nat) (hi : i < ks.length),
        let k := ks[i]'hi
        let t := ts[i]'(by rw [← b4CheckKnotLogs_length ks ts hok]; exact hi)
        ((t.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail ((k.1 : ℝ) / 100) ∧
         2 * stdNormTail ((k.1 : ℝ) / 100) ≤ (t.2 : ℝ) / (b4GSc : ℝ)) →
        0 < t.1 ∧ t.1 ≤ t.2 ∧
        (k.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ∧
        Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ≤ (k.2.2.2.2 : ℝ) / (b4GSc : ℝ) := by
    intro ks
    induction ks with
    | nil =>
      intro ts _ _ i hi; simp at hi
    | cons k ks ih =>
      intro ts hok hmem
      cases ts with
      | nil => simp [b4CheckKnotLogs] at hok
      | cons t ts =>
        have hok' := hok
        simp only [b4CheckKnotLogs, Bool.and_eq_true] at hok'
        have hrec := ih ts hok'.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        intro i hi
        dsimp only
        intro ht
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at ht ⊢
          have hk_mem := hmem k (List.mem_cons_self ..)
          have hok0 := hok'.1
          split_ifs at hok0 with hk0
          · have hk1 : k.1 = 0 := by simpa using hk0
            simp only [decide_eq_true_eq, beq_iff_eq] at hok0
            obtain ⟨⟨⟨hg1, hg2⟩, ht1⟩, ht12⟩ := hok0
            refine ⟨ht1, ht12, ?_, ?_⟩
            · rw [hk1, hg1]; norm_num [invMillsNorm_eq le_rfl, stdNormTail_zero]
            · rw [hk1, hg2]; norm_num [invMillsNorm_eq le_rfl, stdNormTail_zero]
          · simp only [decide_eq_true_eq] at hok0
            obtain ⟨⟨⟨⟨ht1, ht12⟩, hgle⟩, himnL⟩, himnH⟩ := hok0
            refine ⟨ht1, ht12, ?_, ?_⟩
            · have hG := b4GSc_pos
              have hGi : (0 : Int) < b4GSc := by decide
              have ht1R : (0 : ℝ) < (t.1 : ℝ) := by exact_mod_cast ht1
              have ht2R : (0 : ℝ) < (t.2 : ℝ) := by exact_mod_cast (lt_of_lt_of_le ht1 ht12)
              have hek := b4KnotExp_sound hk_mem
              have hmax := of_decide_eq_true (List.all_eq_true.mp b4KnotTable_max_g k hk_mem)
              have hep := b4ExpPos8_sound k.2.2.2.1 (by omega)
              have h1 := b4Fdiv_le ((k.2.1 : Int) * b4GSc) t.2 (lt_of_lt_of_le ht1 ht12)
              have h2 : (b4Fdiv ((k.2.1 : Int) * b4GSc) t.2 : ℝ) / (b4GSc : ℝ) ≤
                  ((k.2.1 : ℝ) / (b4GSc : ℝ)) / ((t.2 : ℝ) / (b4GSc : ℝ)) := by
                rw [div_div_div_cancel_right₀ hG.ne', div_le_div_iff₀ hG ht2R]
                have := (le_div_iff₀ ht2R).mp h1
                push_cast at this; linarith
              have h3 : ((k.2.1 : ℝ) / (b4GSc : ℝ)) / ((t.2 : ℝ) / (b4GSc : ℝ)) ≤
                  invMillsNorm ((k.1 : ℝ) / 100) := by
                rw [invMillsNorm_eq (by positivity)]
                exact div_le_div₀ (Real.exp_pos _).le hek.1 (mul_pos (by norm_num) (stdNormTail_pos _)) ht.2
              have h4 : ((b4ExpPos8 k.2.2.2.1).2 : ℝ) / (b4GSc : ℝ) ≤
                  (b4Fdiv ((k.2.1 : Int) * b4GSc) t.2 : ℝ) / (b4GSc : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast himnL) hG.le
              rw [Real.le_log_iff_exp_le (invMillsNorm_pos _)]
              exact hep.2.trans (h4.trans (h2.trans h3))
            · have hG := b4GSc_pos
              have ht1R : (0 : ℝ) < (t.1 : ℝ) := by exact_mod_cast ht1
              have hek := b4KnotExp_sound hk_mem
              have hmax := of_decide_eq_true (List.all_eq_true.mp b4KnotTable_max_g k hk_mem)
              have hep := b4ExpPos8_sound k.2.2.2.2 hmax
              have h1 := le_b4Cdiv ((k.2.2.1 : Int) * b4GSc) t.1 ht1
              have h2 : ((k.2.2.1 : ℝ) / (b4GSc : ℝ)) / ((t.1 : ℝ) / (b4GSc : ℝ)) ≤
                  (b4Cdiv ((k.2.2.1 : Int) * b4GSc) t.1 : ℝ) / (b4GSc : ℝ) := by
                rw [div_div_div_cancel_right₀ hG.ne', div_le_div_iff₀ ht1R hG]
                have := (div_le_iff₀ ht1R).mp h1
                push_cast at this; linarith
              have h3 : invMillsNorm ((k.1 : ℝ) / 100) ≤
                  ((k.2.2.1 : ℝ) / (b4GSc : ℝ)) / ((t.1 : ℝ) / (b4GSc : ℝ)) := by
                rw [invMillsNorm_eq (by positivity)]
                exact div_le_div₀ (by positivity) hek.2 (div_pos ht1R hG) ht.1
              have h4 : (b4Cdiv ((k.2.2.1 : Int) * b4GSc) t.1 : ℝ) / (b4GSc : ℝ) ≤
                  ((b4ExpPos8 k.2.2.2.2).1 : ℝ) / (b4GSc : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast himnH) hG.le
              rw [Real.log_le_iff_le_exp (invMillsNorm_pos _)]
              exact h3.trans (h2.trans (h4.trans hep.1))
        | succ j =>
          simpa using hrec j (by simp at hi; omega) (by simpa using ht)
  intro i hi
  have h := haux b4KnotTable b4T2Bounds b4CheckKnotLogs_all (fun _ h => h) i hi
  exact h (b4T2Bounds_sound i hi)


@[expose] def B4SegValid (s : B4Seg) : Prop :=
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
  let m0 := s.2.2.2.2.2.2.2.2.2.2.2.1
  let m1 := s.2.2.2.2.2.2.2.2.2.2.2.2.1
  let m2 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let w0 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let w1 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let le1 := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  0 ≤ a ∧ a < b ∧
  (gL0 : ℝ) / G ≤ Real.log (invMillsNorm a) ∧
  (gL1 : ℝ) / G ≤ Real.log (invMillsNorm b) ∧
  Real.log (invMillsNorm b) ≤ (gH1 : ℝ) / G ∧
  (∀ t ∈ Icc a b, (alCB : ℝ) / G + ((blC : ℝ) / G) * t ≤ Real.log (invMillsNorm t)) ∧
  (∀ t ∈ Icc a b, Real.log (invMillsNorm t) ≤ (ahB : ℝ) / G + ((bhR : ℝ) / G) * t) ∧
  (alCB : ℝ) / G + ((blC : ℝ) / G) * a ≤ (gL0 : ℝ) / G ∧
  (alCB : ℝ) / G + ((blC : ℝ) / G) * b ≤ (gL1 : ℝ) / G ∧
  (y0hB : ℝ) / G ≤ (ahB : ℝ) / G + ((bhR : ℝ) / G) * a ∧
  (ahB : ℝ) / G + ((bhR : ℝ) / G) * b ≤ (y1hB : ℝ) / G ∧
  ((m0.1 : ℝ) / G ≤ 2 * ∫ t in a..b, stdGaussPdf t ∧
   2 * ∫ t in a..b, stdGaussPdf t ≤ (m0.2 : ℝ) / G) ∧
  ((m1.1 : ℝ) / G ≤ 2 * ∫ t in a..b, t * stdGaussPdf t ∧
   2 * ∫ t in a..b, t * stdGaussPdf t ≤ (m1.2 : ℝ) / G) ∧
  ((m2.1 : ℝ) / G ≤ 2 * ∫ t in a..b, t ^ 2 * stdGaussPdf t ∧
   2 * ∫ t in a..b, t ^ 2 * stdGaussPdf t ≤ (m2.2 : ℝ) / G) ∧
  ((w0.1 : ℝ) / G ≤ 2 * ∫ t in a..b, hermite2 t * stdGaussPdf t ∧
   2 * ∫ t in a..b, hermite2 t * stdGaussPdf t ≤ (w0.2 : ℝ) / G) ∧
  ((w1.1 : ℝ) / G ≤ 2 * ∫ t in a..b, t * hermite2 t * stdGaussPdf t ∧
   2 * ∫ t in a..b, t * hermite2 t * stdGaussPdf t ≤ (w1.2 : ℝ) / G) ∧
  (le1 = true → b ≤ 1) ∧ (le1 = false → 1 ≤ a)

private lemma gauss_interval_hermite2 (a b : ℝ) :
    2 * ∫ t in a..b, hermite2 t * stdGaussPdf t =
      (a * (2 * stdGaussPdf a) - b * (2 * stdGaussPdf b)) * (Real.sqrt 2)⁻¹ := by
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * stdGaussPdf t) volume a b :=
    ((continuous_pow 2).mul stdGaussPdf_continuous).intervalIntegrable a b
  have hint0 : IntervalIntegrable stdGaussPdf volume a b :=
    stdGaussPdf_continuous.intervalIntegrable a b
  have hfun : (fun t : ℝ => hermite2 t * stdGaussPdf t) =
      fun t => (Real.sqrt 2)⁻¹ * (t ^ 2 * stdGaussPdf t - stdGaussPdf t) := by
    ext t; unfold hermite2; ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint2 hint0,
      gauss_interval_moment_2]
  ring

private lemma gauss_interval_mul_hermite2 (a b : ℝ) :
    2 * ∫ t in a..b, t * hermite2 t * stdGaussPdf t =
      ((1 + a ^ 2) * (2 * stdGaussPdf a) - (1 + b ^ 2) * (2 * stdGaussPdf b)) * (Real.sqrt 2)⁻¹ := by
  have hint3 : IntervalIntegrable (fun t : ℝ => t ^ 3 * stdGaussPdf t) volume a b :=
    ((continuous_pow 3).mul stdGaussPdf_continuous).intervalIntegrable a b
  have hint1 : IntervalIntegrable (fun t : ℝ => t * stdGaussPdf t) volume a b :=
    (continuous_id.mul stdGaussPdf_continuous).intervalIntegrable a b
  have hfun : (fun t : ℝ => t * hermite2 t * stdGaussPdf t) =
      fun t => (Real.sqrt 2)⁻¹ * (t ^ 3 * stdGaussPdf t - t * stdGaussPdf t) := by
    ext t; unfold hermite2; ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint3 hint1,
      gauss_interval_moment_3, gauss_interval_moment_1]
  ring

private lemma fdiv_mul_right (q b : Int) (hb : 0 < b) : (q * b).fdiv b = q := by
  have h1 := Int.fdiv_mul_add_fmod (q * b) b
  have h2 := Int.fmod_nonneg_of_pos (q * b) hb
  have h3 := Int.fmod_lt_of_pos (q * b) hb
  nlinarith

private lemma b4BuildSegsStep_valid
    (k0 k1 : Nat × Nat × Nat × Nat × Nat) (t0 t1 iv : Int × Int)
    (ht0_pos : 0 < t0.1) (_ht0_le : t0.1 ≤ t0.2)
    (he0L : (k0.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(((k0.1 : ℝ) / 100) ^ 2 / 2)))
    (he0H : Real.exp (-(((k0.1 : ℝ) / 100) ^ 2 / 2)) ≤ (k0.2.2.1 : ℝ) / (b4GSc : ℝ))
    (hT0L : (t0.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail ((k0.1 : ℝ) / 100))
    (_hT0H : 2 * stdNormTail ((k0.1 : ℝ) / 100) ≤ (t0.2 : ℝ) / (b4GSc : ℝ))
    (hg0L : (k0.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k0.1 : ℝ) / 100)))
    (hg0H : Real.log (invMillsNorm ((k0.1 : ℝ) / 100)) ≤ (k0.2.2.2.2 : ℝ) / (b4GSc : ℝ))
    (ht1_pos : 0 < t1.1) (ht1_le : t1.1 ≤ t1.2)
    (he1L : (k1.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(((k1.1 : ℝ) / 100) ^ 2 / 2)))
    (he1H : Real.exp (-(((k1.1 : ℝ) / 100) ^ 2 / 2)) ≤ (k1.2.2.1 : ℝ) / (b4GSc : ℝ))
    (_hT1L : (t1.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail ((k1.1 : ℝ) / 100))
    (hT1H : 2 * stdNormTail ((k1.1 : ℝ) / 100) ≤ (t1.2 : ℝ) / (b4GSc : ℝ))
    (hg1L : (k1.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k1.1 : ℝ) / 100)))
    (hg1H : Real.log (invMillsNorm ((k1.1 : ℝ) / 100)) ≤ (k1.2.2.2.2 : ℝ) / (b4GSc : ℝ))
    (hlt01 : k0.1 < k1.1) (hsp01 : k1.1 ≤ 100 ∨ 100 ≤ k0.1)
    (hivL : (iv.1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in ((k0.1 : ℝ) / 100)..((k1.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)))
    (hivH : ∫ t in ((k0.1 : ℝ) / 100)..((k1.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ≤ (iv.2 : ℝ) / (b4GSc : ℝ)) :
    let a : Int := (k0.1 : Int) * 10000000
    let b : Int := (k1.1 : Int) * 10000000
    let h := b - a
    let pL := b4Fdiv (b4A0Lo * iv.1) b4GSc
    let pH := b4Cdiv (b4A0Hi * iv.2) b4GSc
    let paL0 := b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc
    let paH0 := b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc
    let paL1 := b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc
    let paH1 := b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc
    let m0 := (pL, pH)
    let m1 := (paL0 - paH1, paH0 - paL1)
    let ap := b4Imul (a, a) (paL0, paH0)
    let bp := b4Imul (b, b) (paL1, paH1)
    let m20 := (ap.1 - bp.2, ap.2 - bp.1)
    let m2 := (pL + m20.1, pH + m20.2)
    let w0 := b4Imul m20 (b4InvS2Lo, b4InvS2Hi)
    let ca := b4GSc + b4Fdiv (a * a) b4GSc
    let cb := b4GSc + b4Fdiv (b * b) b4GSc
    let ap3 := b4Imul (ca, ca) (paL0, paH0)
    let bp3 := b4Imul (cb, cb) (paL1, paH1)
    let w1 := b4Imul (ap3.1 - bp3.2, ap3.2 - bp3.1) (b4InvS2Lo, b4InvS2Hi)
    let imnH0 := b4Cdiv ((k0.2.2.1 : Int) * b4GSc) t0.1
    let imH0 := b4Cdiv (b4A0Hi * imnH0) b4GSc
    let imnL1 := b4Fdiv ((k1.2.1 : Int) * b4GSc) t1.2
    let imL1 := b4Fdiv (b4A0Lo * imnL1) b4GSc
    let dgh0 := imH0 - a
    let dgl1 := imL1 - b
    let gL0 : Int := (k0.2.2.2.1 : Int)
    let gL1 : Int := (k1.2.2.2.1 : Int)
    let gH0 : Int := (k0.2.2.2.2 : Int)
    let gH1 : Int := (k1.2.2.2.2 : Int)
    let blC := b4Fdiv ((gL1 - gL0) * b4GSc) h
    let alCB := gL0 - b4Cdiv (blC * a) b4GSc
    let bhR := b4Fdiv (dgh0 + dgl1 + 1) 2
    let ahB := b4Fdiv (gH0 + gH1 + 1) 2 - b4Fdiv (dgh0 * a + dgl1 * b) (2 * b4GSc) + 2
    let y0hB := ahB + b4Fdiv (bhR * a) b4GSc
    let y1hB := ahB + b4Cdiv (bhR * b) b4GSc
    B4SegValid (a, b, gL0, gL1, gH1, blC, alCB, bhR, ahB, y0hB, y1hB, m0, m1, m2, w0, w1, decide (k1.1 <= 100)) := by
  dsimp only
  have hG := b4GSc_pos
  have hGi : (0 : Int) < b4GSc := by decide
  have ha0 := b4A0_sound
  have hs2 := b4InvS2_sound
  have ha_eq : (((k0.1 : Int) * 10000000 : Int) : ℝ) / (b4GSc : ℝ) = (k0.1 : ℝ) / 100 := by
    unfold b4GSc; push_cast; ring
  have hb_eq : (((k1.1 : Int) * 10000000 : Int) : ℝ) / (b4GSc : ℝ) = (k1.1 : ℝ) / 100 := by
    unfold b4GSc; push_cast; ring
  set aR : ℝ := (k0.1 : ℝ) / 100
  set bR : ℝ := (k1.1 : ℝ) / 100
  have haR_nn : 0 ≤ aR := by dsimp only [aR]; positivity
  have habR : aR < bR := by
    dsimp only [aR, bR]
    have hltR : (k0.1 : ℝ) < (k1.1 : ℝ) := by exact_mod_cast hlt01
    linarith only [hltR]
  have hh_pos : (0 : Int) < (k1.1 : Int) * 10000000 - (k0.1 : Int) * 10000000 := by omega
  have hh_eq : (((k1.1 : Int) * 10000000 - (k0.1 : Int) * 10000000 : Int) : ℝ) / (b4GSc : ℝ) = bR - aR := by
    unfold b4GSc; dsimp only [aR, bR]; push_cast; ring
  have h2int_eq : 2 * ∫ t in aR..bR, stdGaussPdf t =
      Real.sqrt (2 / Real.pi) * ∫ t in aR..bR, Real.exp (-(t ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => stdGaussPdf_two_eq t)
  have hint_nn : 0 ≤ ∫ t in aR..bR, Real.exp (-(t ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg habR.le (fun _ _ => (Real.exp_pos _).le)
  have hm0L : (b4Fdiv (b4A0Lo * iv.1) b4GSc : ℝ) / (b4GSc : ℝ) ≤ 2 * ∫ t in aR..bR, stdGaussPdf t := by
    have h1 := b4MulIvLo_sound b4A0Lo iv.1 iv.2 hivL hivH
    have hpos : (0 : Int) ≤ b4A0Lo := by decide
    unfold b4MulIvLo at h1; simp only [hpos, ↓reduceIte] at h1
    rw [h2int_eq]; exact h1.trans (mul_le_mul_of_nonneg_right ha0.1 hint_nn)
  have hm0H : 2 * ∫ t in aR..bR, stdGaussPdf t ≤ (b4Cdiv (b4A0Hi * iv.2) b4GSc : ℝ) / (b4GSc : ℝ) := by
    have h1 := b4MulIvHi_sound b4A0Hi iv.1 iv.2 hivL hivH
    have hpos : (0 : Int) ≤ b4A0Hi := by decide
    unfold b4MulIvHi at h1; simp only [hpos, ↓reduceIte] at h1
    rw [h2int_eq]; exact (mul_le_mul_of_nonneg_right ha0.2 hint_nn).trans h1
  have hpa0L : (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc : ℝ) / (b4GSc : ℝ) ≤ 2 * stdGaussPdf aR := by
    have h1 := b4MulIvLo_sound b4A0Lo (k0.2.1 : Int) (k0.2.2.1 : Int)
      (by simpa [aR] using he0L) (by simpa [aR] using he0H)
    have hpos : (0 : Int) ≤ b4A0Lo := by decide
    unfold b4MulIvLo at h1; simp only [hpos, ↓reduceIte] at h1
    rw [stdGaussPdf_two_eq]; exact h1.trans (mul_le_mul_of_nonneg_right ha0.1 (Real.exp_pos _).le)
  have hpa0H : 2 * stdGaussPdf aR ≤ (b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc : ℝ) / (b4GSc : ℝ) := by
    have h1 := b4MulIvHi_sound b4A0Hi (k0.2.1 : Int) (k0.2.2.1 : Int)
      (by simpa [aR] using he0L) (by simpa [aR] using he0H)
    have hpos : (0 : Int) ≤ b4A0Hi := by decide
    unfold b4MulIvHi at h1; simp only [hpos, ↓reduceIte] at h1
    rw [stdGaussPdf_two_eq]; exact (mul_le_mul_of_nonneg_right ha0.2 (Real.exp_pos _).le).trans h1
  have hpa1L : (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc : ℝ) / (b4GSc : ℝ) ≤ 2 * stdGaussPdf bR := by
    have h1 := b4MulIvLo_sound b4A0Lo (k1.2.1 : Int) (k1.2.2.1 : Int)
      (by simpa [bR] using he1L) (by simpa [bR] using he1H)
    have hpos : (0 : Int) ≤ b4A0Lo := by decide
    unfold b4MulIvLo at h1; simp only [hpos, ↓reduceIte] at h1
    rw [stdGaussPdf_two_eq]; exact h1.trans (mul_le_mul_of_nonneg_right ha0.1 (Real.exp_pos _).le)
  have hpa1H : 2 * stdGaussPdf bR ≤ (b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc : ℝ) / (b4GSc : ℝ) := by
    have h1 := b4MulIvHi_sound b4A0Hi (k1.2.1 : Int) (k1.2.2.1 : Int)
      (by simpa [bR] using he1L) (by simpa [bR] using he1H)
    have hpos : (0 : Int) ≤ b4A0Hi := by decide
    unfold b4MulIvHi at h1; simp only [hpos, ↓reduceIte] at h1
    rw [stdGaussPdf_two_eq]; exact (mul_le_mul_of_nonneg_right ha0.2 (Real.exp_pos _).le).trans h1
  set aI : Int := (k0.1 : Int) * 10000000
  set bI : Int := (k1.1 : Int) * 10000000
  set hI : Int := bI - aI
  set gL0 : Int := (k0.2.2.2.1 : Int)
  set gL1 : Int := (k1.2.2.2.1 : Int)
  set gH0 : Int := (k0.2.2.2.2 : Int)
  set gH1 : Int := (k1.2.2.2.2 : Int)
  set blC : Int := b4Fdiv ((gL1 - gL0) * b4GSc) hI
  set alCB : Int := gL0 - b4Cdiv (blC * aI) b4GSc
  have hblC_le : (blC : ℝ) / (b4GSc : ℝ) ≤ ((gL1 : ℝ) / (b4GSc : ℝ) - (gL0 : ℝ) / (b4GSc : ℝ)) / (bR - aR) := by
    have h1 := b4Fdiv_le ((gL1 - gL0) * b4GSc) hI hh_pos
    have hhR : (0 : ℝ) < (hI : ℝ) := by exact_mod_cast hh_pos
    rw [← hh_eq, ← sub_div, div_div_div_cancel_right₀ hG.ne', div_le_div_iff₀ hG hhR]
    have h2 := (le_div_iff₀ hhR).mp h1
    push_cast at h2; linarith only [h2]
  have halCB_le : (alCB : ℝ) / (b4GSc : ℝ) + ((blC : ℝ) / (b4GSc : ℝ)) * aR ≤ (gL0 : ℝ) / (b4GSc : ℝ) := by
    dsimp only [alCB]
    have h1 := le_b4Cdiv (blC * aI) b4GSc hGi
    rw [← ha_eq, Int.cast_sub, sub_div, div_mul_div_comm]
    have h2 : ((blC : ℝ) * (aI : ℝ)) / ((b4GSc : ℝ) * (b4GSc : ℝ)) ≤
        (b4Cdiv (blC * aI) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hG hG) hG]
      have h3 := (div_le_iff₀ hG).mp h1
      push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hR : (b4Cdiv (blC * aI) b4GSc : ℝ) * ((b4GSc : ℝ) * (b4GSc : ℝ)) =
          (b4Cdiv (blC * aI) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hR]
    linarith only [h2]
  have hchord_b : (alCB : ℝ) / (b4GSc : ℝ) + ((blC : ℝ) / (b4GSc : ℝ)) * bR ≤ (gL1 : ℝ) / (b4GSc : ℝ) := by
    have hba : 0 < bR - aR := sub_pos.mpr habR
    have h1 : ((blC : ℝ) / (b4GSc : ℝ)) * (bR - aR) ≤ (gL1 : ℝ) / (b4GSc : ℝ) - (gL0 : ℝ) / (b4GSc : ℝ) :=
      (le_div_iff₀ hba).mp hblC_le
    linarith only [h1, halCB_le]
  have hchord : ∀ t ∈ Icc aR bR,
      (alCB : ℝ) / (b4GSc : ℝ) + ((blC : ℝ) / (b4GSc : ℝ)) * t ≤ Real.log (invMillsNorm t) := by
    intro t ht
    have hba : 0 < bR - aR := sub_pos.mpr habR
    have h1 : ((blC : ℝ) / (b4GSc : ℝ)) * (t - aR) ≤
        ((gL1 : ℝ) / (b4GSc : ℝ) - (gL0 : ℝ) / (b4GSc : ℝ)) / (bR - aR) * (t - aR) :=
      mul_le_mul_of_nonneg_right hblC_le (sub_nonneg.mpr ht.1)
    have h2 : (gL0 : ℝ) / (b4GSc : ℝ) + ((gL1 : ℝ) / (b4GSc : ℝ) - (gL0 : ℝ) / (b4GSc : ℝ)) / (bR - aR) * (t - aR) ≤
        Real.log (invMillsNorm aR) +
          (Real.log (invMillsNorm bR) - Real.log (invMillsNorm aR)) / (bR - aR) * (t - aR) := by
      set θ := (t - aR) / (bR - aR)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
      have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith only [ht.2])
      have hL : (gL0 : ℝ) / (b4GSc : ℝ) + ((gL1 : ℝ) / (b4GSc : ℝ) - (gL0 : ℝ) / (b4GSc : ℝ)) / (bR - aR) * (t - aR) =
          (1 - θ) * ((gL0 : ℝ) / (b4GSc : ℝ)) + θ * ((gL1 : ℝ) / (b4GSc : ℝ)) := by
        dsimp only [θ]; field_simp [hba.ne']; ring
      have hR : Real.log (invMillsNorm aR) + (Real.log (invMillsNorm bR) - Real.log (invMillsNorm aR)) / (bR - aR) * (t - aR) =
          (1 - θ) * Real.log (invMillsNorm aR) + θ * Real.log (invMillsNorm bR) := by
        dsimp only [θ]; field_simp [hba.ne']; ring
      rw [hL, hR]
      have hg0L' : (gL0 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm aR) := by simpa [gL0, aR] using hg0L
      have hg1L' : (gL1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm bR) := by simpa [gL1, bR] using hg1L
      nlinarith only [hθ0, hθ1, hg0L', hg1L']
    have hch := chord_le_log_invMills haR_nn habR ht
    have hshift : Real.log (invMillsNorm aR) +
        (Real.log (invMillsNorm bR) - Real.log (invMillsNorm aR)) / (bR - aR) * (t - aR) ≤
        Real.log (invMillsNorm t) := by
      rw [log_invMillsNorm_eq, log_invMillsNorm_eq, log_invMillsNorm_eq]
      have hcancel : Real.log (invMills bR) - Real.log (Real.sqrt (2 / Real.pi)) -
          (Real.log (invMills aR) - Real.log (Real.sqrt (2 / Real.pi))) =
          Real.log (invMills bR) - Real.log (invMills aR) := by ring
      rw [hcancel]; linarith only [hch]
    linarith only [halCB_le, h1, h2, hshift]
  set imnH0 := b4Cdiv ((k0.2.2.1 : Int) * b4GSc) t0.1
  set imH0 := b4Cdiv (b4A0Hi * imnH0) b4GSc
  set imnL1 := b4Fdiv ((k1.2.1 : Int) * b4GSc) t1.2
  set imL1 := b4Fdiv (b4A0Lo * imnL1) b4GSc
  set dgh0 := imH0 - aI
  set dgl1 := imL1 - bI
  set bhR := b4Fdiv (dgh0 + dgl1 + 1) 2
  set ahB := b4Fdiv (gH0 + gH1 + 1) 2 - b4Fdiv (dgh0 * aI + dgl1 * bI) (2 * b4GSc) + 2
  have ht0R : (0 : ℝ) < (t0.1 : ℝ) := by exact_mod_cast ht0_pos
  have ht1R : (0 : ℝ) < (t1.2 : ℝ) := by exact_mod_cast (lt_of_lt_of_le ht1_pos ht1_le)
  have him0 : invMills aR ≤ (imH0 : ℝ) / (b4GSc : ℝ) := by
    have h1 : invMillsNorm aR ≤ (imnH0 : ℝ) / (b4GSc : ℝ) := by
      have hc := le_b4Cdiv ((k0.2.2.1 : Int) * b4GSc) t0.1 ht0_pos
      have h2 : ((k0.2.2.1 : ℝ) / (b4GSc : ℝ)) / ((t0.1 : ℝ) / (b4GSc : ℝ)) ≤ (imnH0 : ℝ) / (b4GSc : ℝ) := by
        rw [div_div_div_cancel_right₀ hG.ne', div_le_div_iff₀ ht0R hG]
        have h3 := (div_le_iff₀ ht0R).mp hc; push_cast at h3; linarith only [h3]
      rw [invMillsNorm_eq haR_nn]
      exact (div_le_div₀ (by positivity) (by simpa [aR] using he0H) (div_pos ht0R hG) (by simpa [aR] using hT0L)).trans h2
    have hm_eq : invMills aR = Real.sqrt (2 / Real.pi) * invMillsNorm aR := by
      unfold invMillsNorm
      have ha0p : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)).ne'
      field_simp [ha0p]
    have hmul := b4MulIvHi_sound b4A0Hi 0 imnH0 (by simp [(invMillsNorm_pos aR).le]) h1
    have hpos : (0 : Int) ≤ b4A0Hi := by decide
    unfold b4MulIvHi at hmul; simp only [hpos, ↓reduceIte] at hmul
    rw [hm_eq]; exact (mul_le_mul_of_nonneg_right ha0.2 (invMillsNorm_pos aR).le).trans hmul
  have him1 : (imL1 : ℝ) / (b4GSc : ℝ) ≤ invMills bR := by
    have h1 : (imnL1 : ℝ) / (b4GSc : ℝ) ≤ invMillsNorm bR := by
      have hf := b4Fdiv_le ((k1.2.1 : Int) * b4GSc) t1.2 (lt_of_lt_of_le ht1_pos ht1_le)
      have h2 : (imnL1 : ℝ) / (b4GSc : ℝ) ≤ ((k1.2.1 : ℝ) / (b4GSc : ℝ)) / ((t1.2 : ℝ) / (b4GSc : ℝ)) := by
        rw [div_div_div_cancel_right₀ hG.ne', div_le_div_iff₀ hG ht1R]
        have h3 := (le_div_iff₀ ht1R).mp hf; push_cast at h3; linarith only [h3]
      rw [invMillsNorm_eq (haR_nn.trans habR.le)]
      exact h2.trans (div_le_div₀ (Real.exp_pos _).le (by simpa [bR] using he1L) (mul_pos (by norm_num) (stdNormTail_pos _)) (by simpa [bR] using hT1H))
    have hm_eq : invMills bR = Real.sqrt (2 / Real.pi) * invMillsNorm bR := by
      unfold invMillsNorm
      have ha0p : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)).ne'
      field_simp [ha0p]
    have h1' : (imL1 : ℝ) / (b4GSc : ℝ) ≤ ((b4A0Lo : ℝ) / (b4GSc : ℝ)) * ((imnL1 : ℝ) / (b4GSc : ℝ)) := by
      have hf := b4Fdiv_le (b4A0Lo * imnL1) b4GSc hGi
      rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have h3 := (le_div_iff₀ hG).mp hf; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (imL1 : ℝ) * ((b4GSc : ℝ) * (b4GSc : ℝ)) = (imL1 : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hL]
    rw [hm_eq]
    have ha0_nn : 0 ≤ (b4A0Lo : ℝ) / (b4GSc : ℝ) := by unfold b4A0Lo b4GSc; norm_num
    exact h1'.trans ((mul_le_mul_of_nonneg_left h1 ha0_nn).trans (mul_le_mul_of_nonneg_right ha0.1 (invMillsNorm_pos bR).le))
  have hdgh0_ge : invMills aR - aR ≤ (dgh0 : ℝ) / (b4GSc : ℝ) := by
    dsimp only [dgh0]; rw [Int.cast_sub, sub_div, ha_eq]; linarith only [him0]
  have hdgl1_le : (dgl1 : ℝ) / (b4GSc : ℝ) ≤ invMills bR - bR := by
    dsimp only [dgl1]; rw [Int.cast_sub, sub_div, hb_eq]; linarith only [him1]
  have htangent : ∀ t ∈ Icc aR bR,
      Real.log (invMillsNorm t) ≤ (ahB : ℝ) / (b4GSc : ℝ) + ((bhR : ℝ) / (b4GSc : ℝ)) * t := by
    intro t ht
    have ht0 : Real.log (invMillsNorm t) ≤ Real.log (invMillsNorm aR) + (invMills aR - aR) * (t - aR) := by
      rw [log_invMillsNorm_eq, log_invMillsNorm_eq]
      linarith only [log_invMills_le_tangent haR_nn (haR_nn.trans ht.1)]
    have ht1 : Real.log (invMillsNorm t) ≤ Real.log (invMillsNorm bR) + (invMills bR - bR) * (t - bR) := by
      rw [log_invMillsNorm_eq, log_invMillsNorm_eq]
      linarith only [log_invMills_le_tangent (haR_nn.trans habR.le) (haR_nn.trans ht.1)]
    have hu0 : Real.log (invMillsNorm t) ≤ (gH0 : ℝ) / (b4GSc : ℝ) + ((dgh0 : ℝ) / (b4GSc : ℝ)) * (t - aR) := by
      have hm := mul_le_mul_of_nonneg_right hdgh0_ge (sub_nonneg.mpr ht.1)
      have hg0H' : Real.log (invMillsNorm aR) ≤ (gH0 : ℝ) / (b4GSc : ℝ) := by simpa [gH0, aR] using hg0H
      linarith only [ht0, hm, hg0H']
    have hu1 : Real.log (invMillsNorm t) ≤ (gH1 : ℝ) / (b4GSc : ℝ) + ((dgl1 : ℝ) / (b4GSc : ℝ)) * (t - bR) := by
      have hm := mul_le_mul_of_nonpos_right hdgl1_le (sub_nonpos.mpr ht.2)
      have hg1H' : Real.log (invMillsNorm bR) ≤ (gH1 : ℝ) / (b4GSc : ℝ) := by simpa [gH1, bR] using hg1H
      linarith only [ht1, hm, hg1H']
    have hbh : ((dgh0 : ℝ) + (dgl1 : ℝ)) / (2 * (b4GSc : ℝ)) ≤ (bhR : ℝ) / (b4GSc : ℝ) := by
      have h1 : dgh0 + dgl1 ≤ 2 * bhR := int_le_two_mul_fdiv_add_one (dgh0 + dgl1)
      have h1R : (dgh0 : ℝ) + (dgl1 : ℝ) ≤ 2 * (bhR : ℝ) := by exact_mod_cast h1
      rw [div_le_div_iff₀ (by positivity) hG]
      have hm := mul_le_mul_of_nonneg_right h1R hG.le
      have hR : (bhR : ℝ) * (2 * (b4GSc : ℝ)) = 2 * (bhR : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hR]
    have hah1 : ((gH0 : ℝ) + (gH1 : ℝ)) / (2 * (b4GSc : ℝ)) ≤
        (b4Fdiv (gH0 + gH1 + 1) 2 : ℝ) / (b4GSc : ℝ) := by
      have h1 : gH0 + gH1 ≤ 2 * b4Fdiv (gH0 + gH1 + 1) 2 := int_le_two_mul_fdiv_add_one (gH0 + gH1)
      have h1R : (gH0 : ℝ) + (gH1 : ℝ) ≤ 2 * (b4Fdiv (gH0 + gH1 + 1) 2 : ℝ) := by exact_mod_cast h1
      rw [div_le_div_iff₀ (by positivity) hG]
      have hm := mul_le_mul_of_nonneg_right h1R hG.le
      have hR : (b4Fdiv (gH0 + gH1 + 1) 2 : ℝ) * (2 * (b4GSc : ℝ)) =
          2 * (b4Fdiv (gH0 + gH1 + 1) 2 : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hR]
    have hah2 : (b4Fdiv (dgh0 * aI + dgl1 * bI) (2 * b4GSc) : ℝ) / (b4GSc : ℝ) ≤
        ((dgh0 : ℝ) / (b4GSc : ℝ) * aR + (dgl1 : ℝ) / (b4GSc : ℝ) * bR) / 2 := by
      have h1 := b4Fdiv_le (dgh0 * aI + dgl1 * bI) (2 * b4GSc) (by decide)
      rw [← ha_eq, ← hb_eq]
      have hrew : ((dgh0 : ℝ) / (b4GSc : ℝ) * ((aI : ℝ) / (b4GSc : ℝ)) +
          (dgl1 : ℝ) / (b4GSc : ℝ) * ((bI : ℝ) / (b4GSc : ℝ))) / 2 =
          (((dgh0 * aI + dgl1 * bI : Int) : ℝ)) / ((2 * (b4GSc : ℝ)) * (b4GSc : ℝ)) := by push_cast; ring
      rw [hrew, div_le_div_iff₀ hG (by positivity)]
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * b4GSc : Int))).mp h1
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      push_cast at hm
      have hL : (b4Fdiv (dgh0 * aI + dgl1 * bI) (2 * b4GSc) : ℝ) * (2 * (b4GSc : ℝ) * (b4GSc : ℝ)) =
          (b4Fdiv (dgh0 * aI + dgl1 * bI) (2 * b4GSc) : ℝ) * (2 * (b4GSc : ℝ)) * (b4GSc : ℝ) := by ring
      have hR : (((dgh0 * aI + dgl1 * bI : Int) : ℝ)) * (b4GSc : ℝ) =
          ((dgh0 : ℝ) * (aI : ℝ) + (dgl1 : ℝ) * (bI : ℝ)) * (b4GSc : ℝ) := by push_cast; ring
      linarith only [hm, hL, hR]
    have hah : ((gH0 : ℝ) + (gH1 : ℝ)) / (2 * (b4GSc : ℝ)) -
        ((dgh0 : ℝ) / (b4GSc : ℝ) * aR + (dgl1 : ℝ) / (b4GSc : ℝ) * bR) / 2 ≤
        (ahB : ℝ) / (b4GSc : ℝ) := by
      have hah_eq : (ahB : ℝ) / (b4GSc : ℝ) =
          (b4Fdiv (gH0 + gH1 + 1) 2 : ℝ) / (b4GSc : ℝ) -
          (b4Fdiv (dgh0 * aI + dgl1 * bI) (2 * b4GSc) : ℝ) / (b4GSc : ℝ) + (2 : ℝ) / (b4GSc : ℝ) := by
        dsimp only [ahB]; push_cast; ring
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) / (b4GSc : ℝ) := by positivity
      linarith only [hah_eq, hah1, hah2, h2pos]
    have havg : Real.log (invMillsNorm t) ≤
        ((gH0 : ℝ) + (gH1 : ℝ)) / (2 * (b4GSc : ℝ)) -
          ((dgh0 : ℝ) / (b4GSc : ℝ) * aR + (dgl1 : ℝ) / (b4GSc : ℝ) * bR) / 2 +
        (((dgh0 : ℝ) + (dgl1 : ℝ)) / (2 * (b4GSc : ℝ))) * t := by
      have hadd := add_le_add hu0 hu1
      have hrew : ((gH0 : ℝ) / (b4GSc : ℝ) + (dgh0 : ℝ) / (b4GSc : ℝ) * (t - aR) +
          ((gH1 : ℝ) / (b4GSc : ℝ) + (dgl1 : ℝ) / (b4GSc : ℝ) * (t - bR))) / 2 =
          ((gH0 : ℝ) + (gH1 : ℝ)) / (2 * (b4GSc : ℝ)) -
            ((dgh0 : ℝ) / (b4GSc : ℝ) * aR + (dgl1 : ℝ) / (b4GSc : ℝ) * bR) / 2 +
          (((dgh0 : ℝ) + (dgl1 : ℝ)) / (2 * (b4GSc : ℝ))) * t := by ring
      linarith only [hadd, hrew]
    have hbt : (((dgh0 : ℝ) + (dgl1 : ℝ)) / (2 * (b4GSc : ℝ))) * t ≤ ((bhR : ℝ) / (b4GSc : ℝ)) * t :=
      mul_le_mul_of_nonneg_right hbh (haR_nn.trans ht.1)
    linarith only [havg, hah, hbt]
  have hap := b4Imul_sound (aI, aI) (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)
    (le_of_eq ha_eq) (le_of_eq ha_eq.symm) hpa0L hpa0H
  have hbp := b4Imul_sound (bI, bI) (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)
    (le_of_eq hb_eq) (le_of_eq hb_eq.symm) hpa1L hpa1H
  have hm20L : (((b4Imul (aI, aI) (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).1 -
      (b4Imul (bI, bI) (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).2 : Int) : ℝ) / (b4GSc : ℝ) ≤
      aR * (2 * stdGaussPdf aR) - bR * (2 * stdGaussPdf bR) := by
    rw [Int.cast_sub, sub_div]; linarith only [hap.1, hbp.2]
  have hm20H : aR * (2 * stdGaussPdf aR) - bR * (2 * stdGaussPdf bR) ≤
      (((b4Imul (aI, aI) (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).2 -
      (b4Imul (bI, bI) (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).1 : Int) : ℝ) / (b4GSc : ℝ) := by
    rw [Int.cast_sub, sub_div]; linarith only [hap.2, hbp.1]
  have hca_eq : ((b4GSc + b4Fdiv (aI * aI) b4GSc : Int) : ℝ) / (b4GSc : ℝ) = 1 + aR ^ 2 := by
    have hdvd : aI * aI = ((k0.1 : Int) * (k0.1 : Int) * 100000) * b4GSc := by
      dsimp only [aI, b4GSc]; ring
    have hf : b4Fdiv (aI * aI) b4GSc = (k0.1 : Int) * (k0.1 : Int) * 100000 := by
      unfold b4Fdiv; rw [hdvd]; exact fdiv_mul_right _ b4GSc hGi
    rw [hf]; unfold b4GSc; dsimp only [aR]; push_cast; ring
  have hcb_eq : ((b4GSc + b4Fdiv (bI * bI) b4GSc : Int) : ℝ) / (b4GSc : ℝ) = 1 + bR ^ 2 := by
    have hdvd : bI * bI = ((k1.1 : Int) * (k1.1 : Int) * 100000) * b4GSc := by
      dsimp only [bI, b4GSc]; ring
    have hf : b4Fdiv (bI * bI) b4GSc = (k1.1 : Int) * (k1.1 : Int) * 100000 := by
      unfold b4Fdiv; rw [hdvd]; exact fdiv_mul_right _ b4GSc hGi
    rw [hf]; unfold b4GSc; dsimp only [bR]; push_cast; ring
  have hap3 := b4Imul_sound (b4GSc + b4Fdiv (aI * aI) b4GSc, b4GSc + b4Fdiv (aI * aI) b4GSc)
    (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)
    (le_of_eq hca_eq) (le_of_eq hca_eq.symm) hpa0L hpa0H
  have hbp3 := b4Imul_sound (b4GSc + b4Fdiv (bI * bI) b4GSc, b4GSc + b4Fdiv (bI * bI) b4GSc)
    (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)
    (le_of_eq hcb_eq) (le_of_eq hcb_eq.symm) hpa1L hpa1H
  have hw0 := b4Imul_sound
    ((b4Imul (aI, aI) (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).1 -
      (b4Imul (bI, bI) (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).2,
     (b4Imul (aI, aI) (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).2 -
      (b4Imul (bI, bI) (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).1)
    (b4InvS2Lo, b4InvS2Hi) hm20L hm20H hs2.1 hs2.2
  have hm30L : (((b4Imul (b4GSc + b4Fdiv (aI * aI) b4GSc, b4GSc + b4Fdiv (aI * aI) b4GSc)
        (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).1 -
      (b4Imul (b4GSc + b4Fdiv (bI * bI) b4GSc, b4GSc + b4Fdiv (bI * bI) b4GSc)
        (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).2 : Int) : ℝ) / (b4GSc : ℝ) ≤
      (1 + aR ^ 2) * (2 * stdGaussPdf aR) - (1 + bR ^ 2) * (2 * stdGaussPdf bR) := by
    rw [Int.cast_sub, sub_div]; linarith only [hap3.1, hbp3.2]
  have hm30H : (1 + aR ^ 2) * (2 * stdGaussPdf aR) - (1 + bR ^ 2) * (2 * stdGaussPdf bR) ≤
      (((b4Imul (b4GSc + b4Fdiv (aI * aI) b4GSc, b4GSc + b4Fdiv (aI * aI) b4GSc)
        (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).2 -
      (b4Imul (b4GSc + b4Fdiv (bI * bI) b4GSc, b4GSc + b4Fdiv (bI * bI) b4GSc)
        (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).1 : Int) : ℝ) / (b4GSc : ℝ) := by
    rw [Int.cast_sub, sub_div]; linarith only [hap3.2, hbp3.1]
  have hw1 := b4Imul_sound
    ((b4Imul (b4GSc + b4Fdiv (aI * aI) b4GSc, b4GSc + b4Fdiv (aI * aI) b4GSc)
        (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).1 -
      (b4Imul (b4GSc + b4Fdiv (bI * bI) b4GSc, b4GSc + b4Fdiv (bI * bI) b4GSc)
        (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).2,
     (b4Imul (b4GSc + b4Fdiv (aI * aI) b4GSc, b4GSc + b4Fdiv (aI * aI) b4GSc)
        (b4Fdiv (b4A0Lo * (k0.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k0.2.2.1 : Int)) b4GSc)).2 -
      (b4Imul (b4GSc + b4Fdiv (bI * bI) b4GSc, b4GSc + b4Fdiv (bI * bI) b4GSc)
        (b4Fdiv (b4A0Lo * (k1.2.1 : Int)) b4GSc, b4Cdiv (b4A0Hi * (k1.2.2.1 : Int)) b4GSc)).1)
    (b4InvS2Lo, b4InvS2Hi) hm30L hm30H hs2.1 hs2.2
  unfold B4SegValid
  dsimp only
  rw [ha_eq, hb_eq]
  refine ⟨haR_nn, habR, hg0L, hg1L, hg1H,
    hchord, htangent, halCB_le, hchord_b, ?_, ?_, ⟨hm0L, hm0H⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : ((ahB + b4Fdiv (bhR * aI) b4GSc : Int) : ℝ) / (b4GSc : ℝ) =
        (ahB : ℝ) / (b4GSc : ℝ) + (b4Fdiv (bhR * aI) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [Int.cast_add, add_div]
    rw [hsum, ← ha_eq]
    have h1 := b4Fdiv_le (bhR * aI) b4GSc hGi
    have h2 : (b4Fdiv (bhR * aI) b4GSc : ℝ) / (b4GSc : ℝ) ≤ ((bhR : ℝ) / (b4GSc : ℝ)) * ((aI : ℝ) / (b4GSc : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hG (mul_pos hG hG)]
      have h3 := (le_div_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hL : (b4Fdiv (bhR * aI) b4GSc : ℝ) * ((b4GSc : ℝ) * (b4GSc : ℝ)) =
          (b4Fdiv (bhR * aI) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hL]
    linarith only [h2]
  · have hsum : ((ahB + b4Cdiv (bhR * bI) b4GSc : Int) : ℝ) / (b4GSc : ℝ) =
        (ahB : ℝ) / (b4GSc : ℝ) + (b4Cdiv (bhR * bI) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [Int.cast_add, add_div]
    rw [hsum, ← hb_eq]
    have h1 := le_b4Cdiv (bhR * bI) b4GSc hGi
    have h2 : ((bhR : ℝ) / (b4GSc : ℝ)) * ((bI : ℝ) / (b4GSc : ℝ)) ≤ (b4Cdiv (bhR * bI) b4GSc : ℝ) / (b4GSc : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hG hG) hG]
      have h3 := (div_le_iff₀ hG).mp h1; push_cast at h3
      have hm := mul_le_mul_of_nonneg_right h3 hG.le
      have hR : (b4Cdiv (bhR * bI) b4GSc : ℝ) * ((b4GSc : ℝ) * (b4GSc : ℝ)) =
          (b4Cdiv (bhR * bI) b4GSc : ℝ) * (b4GSc : ℝ) * (b4GSc : ℝ) := by ring
      linarith only [hm, hR]
    linarith only [h2]
  · rw [gauss_interval_moment_1, Int.cast_sub, Int.cast_sub, sub_div, sub_div]
    exact ⟨by linarith only [hpa0L, hpa1H], by linarith only [hpa0H, hpa1L]⟩
  · rw [gauss_interval_moment_2, Int.cast_add, Int.cast_add, add_div, add_div]
    exact ⟨by linarith only [hm0L, hm20L], by linarith only [hm0H, hm20H]⟩
  · rw [gauss_interval_hermite2]; exact hw0
  · rw [gauss_interval_mul_hermite2]; exact hw1
  · intro htrue
    have h100 : k1.1 ≤ 100 := of_decide_eq_true htrue
    dsimp only [bR]; have hR : (k1.1 : ℝ) ≤ 100 := by exact_mod_cast h100
    linarith only [hR]
  · intro hfalse
    have hnot : ¬(k1.1 ≤ 100) := by intro h; simp [h] at hfalse
    have h100 : 100 ≤ k0.1 := hsp01.resolve_left hnot
    dsimp only [aR]; have hR : (100 : ℝ) ≤ (k0.1 : ℝ) := by exact_mod_cast h100
    linarith only [hR]

private lemma b4BuildSegsLoop_valid :
    ∀ (k0 : Nat × Nat × Nat × Nat × Nat) (t0 : Int × Int)
      (ks : List (Nat × Nat × Nat × Nat × Nat)) (ts : List (Int × Int)) (ivs : List (Int × Int))
      (hlt : ks.length = ts.length) (hli : ks.length = ivs.length),
      (∀ (i : Nat) (hi : i < ks.length + 1),
        let k := (k0 :: ks)[i]'(by simp; omega)
        let t := (t0 :: ts)[i]'(by simp; omega)
        0 < t.1 ∧ t.1 ≤ t.2 ∧
        (k.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(((k.1 : ℝ) / 100) ^ 2 / 2)) ∧
        Real.exp (-(((k.1 : ℝ) / 100) ^ 2 / 2)) ≤ (k.2.2.1 : ℝ) / (b4GSc : ℝ) ∧
        (t.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail ((k.1 : ℝ) / 100) ∧
        2 * stdNormTail ((k.1 : ℝ) / 100) ≤ (t.2 : ℝ) / (b4GSc : ℝ) ∧
        (k.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ∧
        Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ≤ (k.2.2.2.2 : ℝ) / (b4GSc : ℝ)) →
      (∀ (i : Nat) (hi : i < ks.length),
        let prev := (k0 :: ks)[i]'(by simp; omega)
        let cur := (k0 :: ks)[i + 1]'(by simp; omega)
        let iv := ivs[i]'(by omega)
        prev.1 < cur.1 ∧ (cur.1 ≤ 100 ∨ 100 ≤ prev.1) ∧
        (iv.1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in ((prev.1 : ℝ) / 100)..((cur.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ∧
        ∫ t in ((prev.1 : ℝ) / 100)..((cur.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ≤ (iv.2 : ℝ) / (b4GSc : ℝ)) →
      ∀ s ∈ b4BuildSegsLoop k0 t0 ks ts ivs, B4SegValid s := by
  intro k0 t0 ks
  induction ks generalizing k0 t0 with
  | nil =>
    intro ts ivs _ _ _ _ s hs
    cases ts <;> cases ivs <;> simp [b4BuildSegsLoop] at hs
  | cons k1 krest ih =>
    intro ts ivs hlt hli hkn hiv s hs
    cases ts with
    | nil => simp at hlt
    | cons t1 trest =>
      cases ivs with
      | nil => simp at hli
      | cons iv irest =>
        simp only [b4BuildSegsLoop, List.mem_cons] at hs
        rcases hs with rfl | hs_tail
        · have hk0 := hkn 0 (by simp)
          have hk1 := hkn 1 (by simp)
          have hiv0 := hiv 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk0 hk1 hiv0
          exact b4BuildSegsStep_valid k0 k1 t0 t1 iv
            hk0.1 hk0.2.1 hk0.2.2.1 hk0.2.2.2.1 hk0.2.2.2.2.1 hk0.2.2.2.2.2.1 hk0.2.2.2.2.2.2.1 hk0.2.2.2.2.2.2.2
            hk1.1 hk1.2.1 hk1.2.2.1 hk1.2.2.2.1 hk1.2.2.2.2.1 hk1.2.2.2.2.2.1 hk1.2.2.2.2.2.2.1 hk1.2.2.2.2.2.2.2
            hiv0.1 hiv0.2.1 hiv0.2.2.1 hiv0.2.2.2
        · exact ih k1 t1 trest irest (by simp at hlt; omega) (by simp at hli; omega)
            (fun i hi => by simpa using hkn (i + 1) (by simp; omega))
            (fun i hi => by simpa using hiv (i + 1) (by simp; omega)) s hs_tail

theorem b4SegsLit_valid : ∀ s ∈ b4SegsLit, B4SegValid s := by
  have heq : b4BuildSegs b4KnotTable b4T2Bounds (b4SegIntAux b4KnotTable b4MidExpTable) = b4SegsLit :=
    beq_iff_eq.mp b4SegsLit_eq
  rw [← heq]
  have hmatch := b4MidMatch_ok
  cases hkt : b4KnotTable with
  | nil => exfalso; simp [hkt, b4CheckMidMatch] at hmatch
  | cons k0 krest =>
    have hlenT := b4T2Bounds_length
    cases ht2 : b4T2Bounds with
    | nil => exfalso; rw [hkt, ht2] at hlenT; simp at hlenT
    | cons t0 trest =>
      rw [hkt] at hmatch
      simp only [b4CheckMidMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
      have hsplit : ((k0 :: krest).zip krest).all (fun p => decide (p.2.1 ≤ 100 ∨ 100 ≤ p.1.1)) = true := by
        simpa [hkt] using b4KnotTable_split_100
      have hseg_len : (b4SegIntLoop k0 krest b4MidExpTable).length = krest.length :=
        b4SegIntLoop_length k0 krest b4MidExpTable hmatch.2
      have hseg := b4SegIntLoop_sound k0 krest b4MidExpTable
        (by rw [hkt]; exact List.mem_cons_self ..)
        (fun k hk => by rw [hkt]; exact List.mem_cons_of_mem _ hk)
        (fun m hm => hm) hmatch.2 hsplit
      have hlt : krest.length = trest.length := by rw [hkt, ht2] at hlenT; simp at hlenT; omega
      have hli : krest.length = (b4SegIntLoop k0 krest b4MidExpTable).length := hseg_len.symm
      have hkn : ∀ (i : Nat) (hi : i < krest.length + 1),
          let k := (k0 :: krest)[i]'(by simp; omega)
          let t := (t0 :: trest)[i]'(by simp; omega)
          0 < t.1 ∧ t.1 ≤ t.2 ∧
          (k.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(((k.1 : ℝ) / 100) ^ 2 / 2)) ∧
          Real.exp (-(((k.1 : ℝ) / 100) ^ 2 / 2)) ≤ (k.2.2.1 : ℝ) / (b4GSc : ℝ) ∧
          (t.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail ((k.1 : ℝ) / 100) ∧
          2 * stdNormTail ((k.1 : ℝ) / 100) ≤ (t.2 : ℝ) / (b4GSc : ℝ) ∧
          (k.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ∧
          Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ≤ (k.2.2.2.2 : ℝ) / (b4GSc : ℝ) := by
        intro i hi
        have hi_kt : i < b4KnotTable.length := by rw [hkt]; simpa using hi
        have h1 := b4KnotLogs_sound i hi_kt
        have h2 := b4T2Bounds_sound i hi_kt
        have h3 := b4KnotExp_sound (List.getElem_mem hi_kt)
        have hkeq : b4KnotTable[i]'hi_kt = (k0 :: krest)[i]'(by simp; omega) := by simp [hkt]
        have hteq : b4T2Bounds[i]'(by rw [b4T2Bounds_length]; exact hi_kt) = (t0 :: trest)[i]'(by simp; omega) := by
          simp [ht2]
        rw [hkeq, hteq] at h1 h2
        rw [hkeq] at h3
        exact ⟨h1.1, h1.2.1, h3.1, h3.2, h2.1, h2.2, h1.2.2.1, h1.2.2.2⟩
      have haux_lt : ∀ (p : Nat) (ks : List (Nat × Nat × Nat × Nat × Nat)) (ms : List (Nat × Nat × Nat)),
          b4CheckMidMatchAux p ks ms = true →
          ∀ (j : Nat) (hj : j < ks.length),
            (if h : j = 0 then p else (ks[j - 1]'(by omega)).1) < (ks[j]'hj).1 := by
        intro p ks
        induction ks generalizing p with
        | nil => intro ms _ j hj; simp at hj
        | cons a rest ih =>
          intro ms hm j hj
          cases ms with
          | nil => simp [b4CheckMidMatchAux] at hm
          | cons _ mrest =>
            simp only [b4CheckMidMatchAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
            cases j with
            | zero => simpa using hm.1.1
            | succ j' =>
              cases j' with
              | zero => simpa using ih a.1 mrest hm.2 0 (by simp at hj; omega)
              | succ j'' => simpa using ih a.1 mrest hm.2 (j'' + 1) (by simp at hj; omega)
      have haux_sp : ∀ (k : Nat × Nat × Nat × Nat × Nat) (ks : List (Nat × Nat × Nat × Nat × Nat)),
          ((k :: ks).zip ks).all (fun p => decide (p.2.1 ≤ 100 ∨ 100 ≤ p.1.1)) = true →
          ∀ (j : Nat) (hj : j < ks.length),
            (ks[j]'hj).1 ≤ 100 ∨ 100 ≤ ((k :: ks)[j]'(by simp; omega)).1 := by
        intro k ks
        induction ks generalizing k with
        | nil => intro _ j hj; simp at hj
        | cons a rest ih =>
          intro hsp j hj
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsp
          cases j with
          | zero => simpa using hsp.1
          | succ j' => simpa using ih a hsp.2 j' (by simp at hj; omega)
      have hiv : ∀ (i : Nat) (hi : i < krest.length),
          let prev := (k0 :: krest)[i]'(by simp; omega)
          let cur := (k0 :: krest)[i + 1]'(by simp; omega)
          let iv := (b4SegIntLoop k0 krest b4MidExpTable)[i]'(by omega)
          prev.1 < cur.1 ∧ (cur.1 ≤ 100 ∨ 100 ≤ prev.1) ∧
          (iv.1 : ℝ) / (b4GSc : ℝ) ≤ ∫ t in ((prev.1 : ℝ) / 100)..((cur.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ∧
          ∫ t in ((prev.1 : ℝ) / 100)..((cur.1 : ℝ) / 100), Real.exp (-(t ^ 2 / 2)) ≤ (iv.2 : ℝ) / (b4GSc : ℝ) := by
        intro i hi
        have hlt_i := haux_lt k0.1 krest b4MidExpTable hmatch.2 i hi
        have hsp_i := haux_sp k0 krest hsplit i hi
        have hsg_i := hseg i hi
        cases i with
        | zero => simpa using ⟨hlt_i, hsp_i, hsg_i.1, hsg_i.2⟩
        | succ j => simpa using ⟨hlt_i, hsp_i, hsg_i.1, hsg_i.2⟩
      simpa [b4BuildSegs, b4SegIntAux] using
        b4BuildSegsLoop_valid k0 t0 krest trest (b4SegIntLoop k0 krest b4MidExpTable) hlt hli hkn hiv

private lemma list_last_eq_getLastD {α : Type} :
    ∀ (l : List α) (d : α) (hl : 0 < l.length),
      l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos) = l.getLastD d
  | [], _, hl => by cases hl
  | [_], _, _ => rfl
  | a :: b :: rest, d, _ => by
      have ih := list_last_eq_getLastD (b :: rest) d (Nat.succ_pos _)
      have hd : ∀ (x : α) (xs : List α) (d₁ d₂ : α), (x :: xs).getLastD d₁ = (x :: xs).getLastD d₂ := by
        intro x xs; induction xs generalizing x with
        | nil => intro _ _; rfl
        | cons y ys ihy => intro d₁ d₂; exact ihy y d₁ d₂
      exact ih.trans (hd b rest d a)

private lemma b4Tail_extract (ks : List (Nat × Nat × Nat × Nat × Nat)) (ts : List (Int × Int))
    (hlenK : 0 < ks.length) (hlenT : ts.length = ks.length)
    (hT_all : ∀ (i : Nat) (hi : i < ks.length),
      let t := ts[i]'(by rw [hlenT]; exact hi)
      (t.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail (((ks[i]'hi).1 : ℝ) / 100) ∧
      2 * stdNormTail (((ks[i]'hi).1 : ℝ) / 100) ≤ (t.2 : ℝ) / (b4GSc : ℝ))
    (hL_all : ∀ (i : Nat) (hi : i < ks.length),
      let k := ks[i]'hi
      let t := ts[i]'(by rw [hlenT]; exact hi)
      0 < t.1 ∧ t.1 ≤ t.2 ∧
      (k.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ∧
      Real.log (invMillsNorm ((k.1 : ℝ) / 100)) ≤ (k.2.2.2.2 : ℝ) / (b4GSc : ℝ)) :
    let k := ks.getLastD (0, 0, 0, 0, 0)
    let t := ts.getLastD (0, 0)
    (t.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail ((k.1 : ℝ) / 100) ∧
    2 * stdNormTail ((k.1 : ℝ) / 100) ≤ (t.2 : ℝ) / (b4GSc : ℝ) ∧
    (k.2.2.2.1 : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm ((k.1 : ℝ) / 100)) := by
  have hi : ks.length - 1 < ks.length := Nat.sub_lt hlenK Nat.one_pos
  have hT := hT_all (ks.length - 1) hi
  have hL := hL_all (ks.length - 1) hi
  have hk := list_last_eq_getLastD ks (0, 0, 0, 0, 0) hlenK
  have ht : ts[ks.length - 1]'(by rw [hlenT]; exact hi) = ts.getLastD (0, 0) := by
    have h0 : 0 < ts.length := by omega
    have h1 := list_last_eq_getLastD ts (0, 0) h0
    have h2 : ts[ks.length - 1]'(by rw [hlenT]; exact hi) = ts[ts.length - 1]'(Nat.sub_lt h0 Nat.one_pos) := by
      congr 1; omega
    exact h2.trans h1
  dsimp only at hT hL ⊢
  rw [ht, hk] at hT hL
  exact ⟨hT.1, hT.2, hL.2.2.1⟩

theorem b4Tail_valid :
    (b4TailPt.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * stdNormTail 6 ∧
    2 * stdNormTail 6 ≤ (b4TailPt.2 : ℝ) / (b4GSc : ℝ) ∧
    (b4TailWt.1 : ℝ) / (b4GSc : ℝ) ≤ 2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t ∧
    2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t ≤ (b4TailWt.2 : ℝ) / (b4GSc : ℝ) ∧
    (b4TailG : ℝ) / (b4GSc : ℝ) ≤ Real.log (invMillsNorm 6) := by
  have hok := b4TailCheck_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpt, hwt⟩, hg⟩ := hok
  have hlenK : 0 < b4KnotTable.length := by decide +kernel
  have hlast_600 : (b4KnotTable.getLastD (0, 0, 0, 0, 0)).1 = 600 := by decide +kernel
  have hExt := b4Tail_extract b4KnotTable b4T2Bounds hlenK b4T2Bounds_length b4T2Bounds_sound b4KnotLogs_sound
  dsimp only at hExt
  rw [hpt, hlast_600] at hExt
  norm_num at hExt
  have htail_h2 : 2 * ∫ t in Ioi (6 : ℝ), hermite2 t * stdGaussPdf t =
      (6 * (2 * stdGaussPdf 6)) * (Real.sqrt 2)⁻¹ := by
    have hint2 : IntegrableOn (fun t : ℝ => t ^ 2 * stdGaussPdf t) (Ioi 6) :=
      (integrable_pow_mul_stdGaussPdf 2).integrableOn
    have hint0 : IntegrableOn stdGaussPdf (Ioi 6) := integrable_stdGaussPdf.integrableOn
    have hfun : (fun t : ℝ => hermite2 t * stdGaussPdf t) =
        fun t => (Real.sqrt 2)⁻¹ * (t ^ 2 * stdGaussPdf t - stdGaussPdf t) := by
      ext t; unfold hermite2; ring
    rw [hfun, integral_const_mul, integral_sub hint2 hint0, tail_moment_2 6]
    have hT6 : ∫ t in Ioi (6 : ℝ), stdGaussPdf t = stdNormTail 6 := rfl
    rw [hT6]; ring
  have he6 := b4KnotExp_sound (k := (600, 15, 16, 1609437910, 2772588725)) (by decide +kernel)
  have h15 : (15 : ℝ) / (b4GSc : ℝ) ≤ Real.exp (-(6 ^ 2 / 2)) := by
    convert he6.1 using 2; norm_num
  have h16 : Real.exp (-(6 ^ 2 / 2)) ≤ (16 : ℝ) / (b4GSc : ℝ) := by
    convert he6.2 using 2; norm_num
  have ha0 := b4A0_sound
  have hs2 := b4InvS2_sound
  have hpaL : (b4Fdiv (b4A0Lo * (15 : Int)) b4GSc : ℝ) / (b4GSc : ℝ) ≤ 2 * stdGaussPdf 6 := by
    have h1 := b4MulIvLo_sound b4A0Lo 15 16 h15 h16
    have hpos : (0 : Int) ≤ b4A0Lo := by decide
    unfold b4MulIvLo at h1; simp only [hpos, ↓reduceIte] at h1
    rw [stdGaussPdf_two_eq]; exact h1.trans (mul_le_mul_of_nonneg_right ha0.1 (Real.exp_pos _).le)
  have hpaH : 2 * stdGaussPdf 6 ≤ (b4Cdiv (b4A0Hi * (16 : Int)) b4GSc : ℝ) / (b4GSc : ℝ) := by
    have h1 := b4MulIvHi_sound b4A0Hi 15 16 h15 h16
    have hpos : (0 : Int) ≤ b4A0Hi := by decide
    unfold b4MulIvHi at h1; simp only [hpos, ↓reduceIte] at h1
    rw [stdGaussPdf_two_eq]; exact (mul_le_mul_of_nonneg_right ha0.2 (Real.exp_pos _).le).trans h1
  have h6L : ((6 * b4Fdiv (b4A0Lo * (15 : Int)) b4GSc : Int) : ℝ) / (b4GSc : ℝ) ≤ 6 * (2 * stdGaussPdf 6) := by
    push_cast; rw [mul_div_assoc]; linarith only [hpaL]
  have h6H : 6 * (2 * stdGaussPdf 6) ≤ ((6 * b4Cdiv (b4A0Hi * (16 : Int)) b4GSc : Int) : ℝ) / (b4GSc : ℝ) := by
    push_cast; rw [mul_div_assoc]; linarith only [hpaH]
  have hwt_bd := b4Imul_sound (6 * b4Fdiv (b4A0Lo * (15 : Int)) b4GSc, 6 * b4Cdiv (b4A0Hi * (16 : Int)) b4GSc)
    (b4InvS2Lo, b4InvS2Hi) h6L h6H hs2.1 hs2.2
  rw [hwt] at hwt_bd
  refine ⟨hExt.1, hExt.2.1, ?_, ?_, ?_⟩
  · rw [htail_h2]; exact hwt_bd.1
  · rw [htail_h2]; exact hwt_bd.2
  · rw [← hg]; exact_mod_cast hExt.2.2

end ReverseBrunnMinkowskiLB
