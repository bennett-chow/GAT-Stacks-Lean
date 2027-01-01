import IndexTheory.Index.OriginalHopfConstructedClass
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalHopfClassNaturality
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
open OriginalHopfConstructedClass
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
local instance sphereFree : IsCancelSMul Circle (UnitSphere E) := SphereOrbitPrincipalBundle.freeAction
local instance sphereBundle : FiberBundle Circle (Fiber (X := UnitSphere E)) := SphereOrbitPrincipalBundle.fiberBundle
local instance spherePrincipal : Bundle.IsPrincipalBundle (Fiber (X := UnitSphere E)) := SphereOrbitPrincipalBundle.principalBundle
local instance sphereCompact : CompactSpace (QuotientBase (X := UnitSphere E)) := SphereOrbitPrincipalBundle.compactQuotient

/-- The original Hopf line has a specified integral zero-section class,
constructed using the identity on the original sphere. -/
def projectiveClass (n : ℤ) : integralSingularCohomology 2 (Projectivization ℂ E) :=
  integralClass (ContinuousMap.id (UnitSphere E)) (fun _ _ => rfl) n

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (h : C(UnitSphere E,Y)) (heq : ∀ (z : Circle) x, h (z • x)=z • h x)

omit [FiniteDimensional ℂ E] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))] in
/-- The given projective boundary map is literally the composite of the
sphere quotient homeomorphism and the given equivariant quotient map. -/
theorem baseMap_composition :
    (OrbitLineEulerPullback.baseMap h heq h.continuous).comp
      (baseMap (ContinuousMap.id (UnitSphere E)) (fun _ _ => rfl))=baseMap h heq := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨x,rfl⟩ := ComplexProjectiveLink.isQuotientMap_projection.surjective q
  change OrbitLinePullback.baseMap h heq
    (HopfRestriction.baseMap (ContinuousMap.id (UnitSphere E)) (fun _ _ => rfl)
      (ComplexProjectiveLink.projection x))=HopfRestriction.baseMap h heq (ComplexProjectiveLink.projection x)
  rw [HopfRestriction.baseMap_projection,HopfRestriction.baseMap_projection]
  rfl

variable [CompactSpace (QuotientBase (X := Y))]

/-- The integral class on the ACTUAL Hopf line agrees for every given
retained sphere map. This is a proved class identity, not a supplied Chern
naturality premise. The calibrated projective pairing remains separate. -/
theorem integralClass_independent (n : ℤ) :
    integralClass h heq n=projectiveClass (E := E) n := by
  rw [integralClass_eq_pullback,projectiveClass,integralClass_eq_pullback,
    OrbitLineGlobalThomNaturality.eulerClass_naturality h heq h.continuous]
  rw [← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,baseMap_composition]

/-- Actual restriction of the constructed retained class to the original
projective boundary is the fixed original Hopf zero-section class. -/
theorem retained_class_pullback (n : ℤ) :
    integralSingularCohomologyMap 2 (baseMap h heq)
      (OrbitLineConstructedEulerClass.eulerClass (X := Y) n)=projectiveClass (E := E) n :=
  (integralClass_eq_pullback h heq n).symm.trans (integralClass_independent h heq n)

end IndexTheory.Index.OriginalHopfClassNaturality
#lint- only unusedArguments simpNF checkType synTaut
