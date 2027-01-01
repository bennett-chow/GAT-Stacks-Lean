import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.IntersectionSymmetry
import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.CapDuality
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Perfectness of the actual integral intersection form

Natural evaluation, actual cap duality, and the proved symmetry combine to give
an actual integral self-duality. Integral finite generation is not assumed for
perfectness; it remains explicit in the separate finite-free conclusion.
-/
noncomputable section
namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology

/-- The actual integral H² of a simply connected space is torsion-free,
by the injective natural evaluation into the integral dual. -/
theorem integralH2_isTorsionFree {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] :
    Module.IsTorsionFree ℤ (IntegralH2 X) := by
  let e := integralEvaluationTwoEquiv (X := X)
  exact Function.Injective.moduleIsTorsionFree e e.injective (fun z a => e.map_smul z a)

/-- Integral finite generation is the remaining input needed to obtain freeness.
This does not claim finite generation from real Hodge finiteness. -/
theorem integralH2_free_of_finite {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [Module.Finite ℤ (IntegralH2 X)] : Module.Free ℤ (IntegralH2 X) := by
  let := integralH2_isTorsionFree (X := X)
  infer_instance

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The actual intersection self-duality, obtained from actual UCT and cap duality. -/
def intersectionDualEquiv (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    IntegralH2 M ≃ₗ[ℤ] (IntegralH2 M →ₗ[ℤ] ℤ) :=
  integralEvaluationTwoEquiv.trans
    (LinearEquiv.arrowCongr (capTwoEquiv u hu).symm (LinearEquiv.refl ℤ ℤ))

@[simp] theorem intersectionDualEquiv_apply (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (a b : IntegralH2 M) :
    intersectionDualEquiv u hu a b = intersectionForm u a b := by
  change intersectionForm u b a = intersectionForm u a b
  exact (intersectionForm_isSymm u).eq b a

/-- Actual integral perfectness; no finite-rank or Hodge-theoretic substitute. -/
theorem intersectionForm_isUnimodular (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : IsUnimodular (intersectionForm u) := by
  have h : (intersectionDualEquiv u hu).toLinearMap = intersectionForm u := by
    ext a b
    exact intersectionDualEquiv_apply u hu a b
  rw [IsUnimodular, ← h]
  exact (intersectionDualEquiv u hu).bijective

end IndexTheory.Donaldson
