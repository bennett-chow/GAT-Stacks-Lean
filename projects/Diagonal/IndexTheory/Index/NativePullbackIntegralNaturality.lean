import IndexTheory.Index.NativePullbackIntegralClass
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.NativePullbackIntegralNaturality
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open NativePullbackIntegralClass
variable {X B C : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [CompactSpace (QuotientBase (X := X))] [TopologicalSpace B] [TopologicalSpace C]

/-- The class constructed by the actual zero section on each literal pulled
line is natural under further arbitrary continuous base maps. -/
theorem integralClass_comp (n : ℤ) (f : C(B,QuotientBase (X := X))) (g : C(C,B)) :
    integralSingularCohomologyMap 2 g (integralClass n f) = integralClass n (f.comp g) := by
  rw [integralClass_eq_pullback,integralClass_eq_pullback,integralSingularCohomologyMap_comp]
  rfl

/-- A GIVEN homeomorphism of the retained base gives an injective original
cohomology transport. Vanishing is not introduced by changing its carrier. -/
theorem integralClass_homeomorph_zero_iff (n : ℤ) (e : B ≃ₜ QuotientBase (X := X)) :
    integralClass n (toContinuousMap e)=0 ↔ OrbitLineConstructedEulerClass.eulerClass (X := X) n=0 := by
  rw [integralClass_eq_pullback]
  constructor
  · intro h
    have hi := (integralSingularCohomologyMap_bijective_of_homotopyEquiv e.toHomotopyEquiv 2).injective
    exact hi (h.trans (map_zero (integralSingularCohomologyMap 2 (toContinuousMap e))).symm)
  · intro h
    rw [h,map_zero]

/-- The ENTIRE supplied boundary inclusion uses the same retained base map,
so its class restriction is the pullback along that exact composite. -/
theorem whole_boundary_restriction (n : ℤ) (f : C(B,QuotientBase (X := X))) (A : Set B) :
    integralSingularCohomologyMap 2 (singularSubspaceInclusion A) (integralClass n f) =
      integralClass n (f.comp (singularSubspaceInclusion A)) :=
  integralClass_comp n f (singularSubspaceInclusion A)

end IndexTheory.Index.NativePullbackIntegralNaturality
#lint- only unusedArguments simpNF checkType synTaut
