/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantTangent
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# Global one-parameter subgroups of a smooth Lie group

Local ODE existence at the identity gives uniform local existence everywhere by
left translation. Mathlib's uniform-time extension theorem then gives global
integral curves. Uniqueness proves the subgroup law. This is the Lie-group
construction and does not use a Riemannian exponential or geodesic completeness.
-/

noncomputable section
open Function Set Manifold
open scoped Manifold ContDiff Topology

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- Left translation preserves integral curves of a left-invariant field. -/
theorem isMIntegralCurveOn_mul_left {v : GroupLieAlgebra I G} {γ : ℝ → G}
    {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (mulInvariantVectorField v) s) (a : G) :
    IsMIntegralCurveOn (fun t => a * γ t) (mulInvariantVectorField v) s := by
  intro t ht
  have ha := (contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiableAt
    (x := γ t) (by simp)
  apply (ha.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).congr_mfderiv
  ext
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul]
  exact mfderiv_mul_left_mulInvariantVectorField a (γ t) v

/-- Left translation preserves global integral curves of a left-invariant field. -/
theorem isMIntegralCurve_mul_left {v : GroupLieAlgebra I G} {γ : ℝ → G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v)) (a : G) :
    IsMIntegralCurve (fun t => a * γ t) (mulInvariantVectorField v) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at *
  exact isMIntegralCurveOn_mul_left hγ a

variable [CompleteSpace E] [T2Space G] [BoundarylessManifold I G]

/-- A left-invariant field on a smooth Lie group has a global integral curve
through every point. Completeness is required only of the model vector space. -/
theorem exists_isMIntegralCurve_mulInvariantVectorField (v : GroupLieAlgebra I G)
    (x : G) :
    ∃ γ : ℝ → G, γ 0 = x ∧ IsMIntegralCurve γ (mulInvariantVectorField v) := by
  have hv := (contMDiff_mulInvariantVectorField_smooth (I := I) v).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := I) 0 (hv (1 : G))
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.mp hγ
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε _ x
  intro a
  refine ⟨fun t => a * γ t, by simp [hγ0], ?_⟩
  convert isMIntegralCurveOn_mul_left hγε a using 1
  ext t
  simp [abs_lt]

/-- The unique integral curve of the invariant field with velocity `v` starting
at the identity. Its global existence is a theorem, not an extra hypothesis. -/
def oneParameterCurve (v : GroupLieAlgebra I G) : ℝ → G :=
  (exists_isMIntegralCurve_mulInvariantVectorField v 1).choose

@[simp]
theorem oneParameterCurve_zero (v : GroupLieAlgebra I G) :
    oneParameterCurve v 0 = 1 :=
  (exists_isMIntegralCurve_mulInvariantVectorField v 1).choose_spec.1

theorem isMIntegralCurve_oneParameterCurve (v : GroupLieAlgebra I G) :
    IsMIntegralCurve (oneParameterCurve v) (mulInvariantVectorField v) :=
  (exists_isMIntegralCurve_mulInvariantVectorField v 1).choose_spec.2

/-- The integral-curve characterization determines the constructed curve. -/
theorem eq_oneParameterCurve {v : GroupLieAlgebra I G} {γ : ℝ → G}
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField v)) (h0 : γ 0 = 1) :
    γ = oneParameterCurve v :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    ((contMDiff_mulInvariantVectorField_smooth (I := I) v).of_le (by simp))
    hγ (isMIntegralCurve_oneParameterCurve v) (h0.trans (oneParameterCurve_zero v).symm)

/-- The subgroup law follows from uniqueness of integral curves. -/
theorem oneParameterCurve_add (v : GroupLieAlgebra I G) (s t : ℝ) :
    oneParameterCurve v (s + t) = oneParameterCurve v s * oneParameterCurve v t := by
  have hγ := isMIntegralCurve_oneParameterCurve v
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_mulInvariantVectorField_smooth (I := I) v).of_le (by simp))
    (hγ.comp_add s) (isMIntegralCurve_mul_left hγ (oneParameterCurve v s))
    (by simp)
  simpa [add_comm] using congrFun heq t

theorem continuous_oneParameterCurve (v : GroupLieAlgebra I G) :
    Continuous (oneParameterCurve v) :=
  (isMIntegralCurve_oneParameterCurve v).continuous

/-- The actual manifold derivative at zero is the prescribed tangent vector. -/
theorem hasMFDerivAt_oneParameterCurve_zero (v : GroupLieAlgebra I G) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (oneParameterCurve v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have h := isMIntegralCurve_oneParameterCurve v 0
  have hv : mulInvariantVectorField v (oneParameterCurve v 0) = v := by
    rw [oneParameterCurve_zero, mulInvariantVectorField_one]
  rwa [hv] at h

set_option backward.isDefEq.respectTransparency false in
/-- Scaling the initial velocity scales the time parameter. -/
theorem oneParameterCurve_smul (v : GroupLieAlgebra I G) (a t : ℝ) :
    oneParameterCurve (a • v) t = oneParameterCurve v (t * a) := by
  have hγ := (isMIntegralCurve_oneParameterCurve v).comp_mul a
  have hv : a • mulInvariantVectorField v = mulInvariantVectorField (a • v) := by
    ext g
    simp [mulInvariantVectorField]
  rw [hv] at hγ
  exact (congrFun (eq_oneParameterCurve hγ (by simp)) t).symm

@[simp]
theorem oneParameterCurve_zero_vector (t : ℝ) :
    oneParameterCurve (0 : GroupLieAlgebra I G) t = 1 := by
  have hγ : IsMIntegralCurve (fun _ : ℝ => (1 : G))
      (mulInvariantVectorField (0 : GroupLieAlgebra I G)) :=
    isMIntegralCurve_const (by simp)
  exact (congrFun (eq_oneParameterCurve hγ rfl) t).symm

@[simp]
theorem oneParameterCurve_neg (v : GroupLieAlgebra I G) (t : ℝ) :
    oneParameterCurve v (-t) = (oneParameterCurve v t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← oneParameterCurve_add, neg_add_cancel, oneParameterCurve_zero]

/-- All elements of a single one-parameter subgroup commute. -/
theorem commute_oneParameterCurve (v : GroupLieAlgebra I G) (s t : ℝ) :
    Commute (oneParameterCurve v s) (oneParameterCurve v t) := by
  change oneParameterCurve v s * oneParameterCurve v t =
    oneParameterCurve v t * oneParameterCurve v s
  rw [← oneParameterCurve_add, ← oneParameterCurve_add, add_comm]

/-- The one-parameter subgroup, with the additive source written multiplicatively. -/
def oneParameterSubgroup (v : GroupLieAlgebra I G) : Multiplicative ℝ →* G where
  toFun t := oneParameterCurve v (Multiplicative.toAdd t)
  map_one' := oneParameterCurve_zero v
  map_mul' s t := oneParameterCurve_add v s.toAdd t.toAdd

@[simp]
theorem oneParameterSubgroup_apply (v : GroupLieAlgebra I G) (t : Multiplicative ℝ) :
    oneParameterSubgroup v t = oneParameterCurve v t.toAdd := rfl

/-- The Lie-group exponential is the time-one value of the invariant flow. -/
def exp (v : GroupLieAlgebra I G) : G := oneParameterCurve v 1

@[simp]
theorem exp_zero : exp (0 : GroupLieAlgebra I G) = 1 := oneParameterCurve_zero_vector 1

/-- The exponential on a ray is the corresponding one-parameter subgroup. -/
theorem exp_smul (v : GroupLieAlgebra I G) (t : ℝ) :
    exp (t • v) = oneParameterCurve v t := by
  simpa [exp] using oneParameterCurve_smul v t 1

@[simp]
theorem exp_neg (v : GroupLieAlgebra I G) : exp (-v) = (exp v)⁻¹ := by
  simpa [exp] using oneParameterCurve_smul v (-1) 1

/-- Addition along a single Lie-algebra direction exponentiates to multiplication. -/
theorem exp_add_smul (v : GroupLieAlgebra I G) (s t : ℝ) :
    exp ((s + t) • v) = exp (s • v) * exp (t • v) := by
  simp only [exp_smul, oneParameterCurve_add]

end LieGroup
