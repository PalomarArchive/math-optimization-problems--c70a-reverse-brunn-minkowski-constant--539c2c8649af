module

public import ReverseBrunnMinkowskiLB.BartheIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import ReverseBrunnMinkowskiLB.DisjointPrism


open scoped BigOperators Matrix Pointwise
open Real MeasureTheory Set Finset

public section

namespace ReverseBrunnMinkowskiLB

@[expose] def projCrossPolytope {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) :
    Set (Fin k → ℝ) :=
  {y | ∃ x : Fin n → ℝ, ∑ i : Fin n, |x i| ≤ 1 ∧
    y = fun a => ∑ i : Fin n, Real.sqrt (c i) * x i * u i a}

@[expose] noncomputable def gaugeK {k : ℕ} (K : Set (Fin k → ℝ)) (y : Fin k → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ y ∈ t • K}

lemma zero_mem_projCrossPolytope {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ)) :
    (0 : Fin k → ℝ) ∈ projCrossPolytope c u :=
  ⟨0, by norm_num, by ext a; simp⟩

lemma gaugeK_nonneg {k : ℕ} (K : Set (Fin k → ℝ)) (y : Fin k → ℝ) :
    0 ≤ gaugeK K y :=
  Real.sInf_nonneg (fun _ ht => ht.1.le)

lemma gaugeK_le_of_mem_smul {k : ℕ} {K : Set (Fin k → ℝ)} {y : Fin k → ℝ} {s : ℝ}
    (hs : 0 < s) (hy : y ∈ s • K) : gaugeK K y ≤ s :=
  csInf_le ⟨0, fun _ ht => ht.1.le⟩ ⟨hs, hy⟩

theorem gaugeK_barthePsi_le {k n : ℕ} {c : Fin n → ℝ} {u : Fin n → (Fin k → ℝ)}
    (hc : ∀ i, 0 < c i) (z : Fin k → ℝ) :
    gaugeK (projCrossPolytope c u) (barthePsi c u z) ≤
      ∑ i : Fin n, c i * |tMap (z ⬝ᵥ u i)| := by
  set s := ∑ i : Fin n, c i * |tMap (z ⬝ᵥ u i)|
  obtain ⟨x, hx_norm, hx_eq⟩ := barthePsi_mem_scaled_proj hc z
  by_cases hs : s = 0
  · rw [hs]
    have hpsi0 : barthePsi c u z = 0 := by
      ext a; rw [hx_eq a]
      change s * ∑ i : Fin n, Real.sqrt (c i) * x i * u i a = 0
      rw [hs, zero_mul]
    rw [hpsi0]
    refine le_antisymm ?_ (gaugeK_nonneg _ _) |> le_of_eq
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]
    exact gaugeK_le_of_mem_smul hε ⟨0, zero_mem_projCrossPolytope c u, by simp⟩
  · have hs_pos : 0 < s := lt_of_le_of_ne
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hc i).le (abs_nonneg _))) (Ne.symm hs)
    refine gaugeK_le_of_mem_smul hs_pos ?_
    refine ⟨fun a => ∑ i : Fin n, Real.sqrt (c i) * x i * u i a, ⟨x, hx_norm, rfl⟩, ?_⟩
    ext a; exact (hx_eq a).symm

theorem hasFDerivAt_barthePsi {k n : ℕ} (c : Fin n → ℝ) (u : Fin n → (Fin k → ℝ))
    (z : Fin k → ℝ) :
    HasFDerivAt (barthePsi c u)
      ((frameMat c u (fun i => Real.sqrt (c i) * invMills (z ⬝ᵥ u i))).toLin'.toContinuousLinearMap)
      z := by
  let fcoord : Fin k → (Fin k → ℝ) →ₗ[ℝ] ℝ := fun a =>
    { toFun := fun h => ∑ i : Fin n, c i * Real.sqrt (c i) * invMills (z ⬝ᵥ u i) * u i a * (h ⬝ᵥ u i)
      map_add' := fun x y => by
        simp_rw [add_dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  have hcoord : ∀ a : Fin k,
      HasFDerivAt (fun w : Fin k → ℝ => barthePsi c u w a) (fcoord a).toContinuousLinearMap z := by
    intro a
    have hterm : ∀ i : Fin n,
        HasFDerivAt (fun w : Fin k → ℝ => c i * Real.sqrt (c i) * tMap (w ⬝ᵥ u i) * u i a)
          ((c i * Real.sqrt (c i) * invMills (z ⬝ᵥ u i) * u i a) •
            (({ toFun := fun w : Fin k → ℝ => w ⬝ᵥ u i
                map_add' := fun x y => add_dotProduct x y (u i)
                map_smul' := fun r x => by simp [smul_dotProduct] } : (Fin k → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap))
          z := by
      intro i
      let lin : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun w => w ⬝ᵥ u i
          map_add' := fun x y => add_dotProduct x y (u i)
          map_smul' := fun r x => by simp [smul_dotProduct] }
      have hdot : HasFDerivAt (fun w : Fin k → ℝ => w ⬝ᵥ u i) lin.toContinuousLinearMap z :=
        lin.toContinuousLinearMap.hasFDerivAt
      have hcomp := (hasDerivAt_tMap (z ⬝ᵥ u i)).comp_hasFDerivAt z hdot
      have hmul := (hcomp.const_mul (c i * Real.sqrt (c i))).mul_const (u i a)
      refine hmul.congr_fderiv ?_
      ext h
      simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul, lin,
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    refine hsum.congr_fderiv ?_
    ext h
    simp only [sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul, fcoord, LinearMap.coe_mk, AddHom.coe_mk]
  have hpi := hasFDerivAt_pi.mpr hcoord
  refine hpi.congr_fderiv ?_
  ext h a
  simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
    fcoord, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
    frameMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

theorem gamma_integral_nat (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  have heq : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((k : ℝ) + 1 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    have : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
    rw [this, Real.rpow_natCast, mul_comm]
  rw [heq, ← h]

end ReverseBrunnMinkowskiLB
