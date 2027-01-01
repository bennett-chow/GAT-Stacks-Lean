import IndexTheory.Index.OrbitLineConstructedEulerClass
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.NativePullbackIntegralClass
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
variable {X B : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [TopologicalSpace B] (n : ℤ) (f : C(B,QuotientBase (X := X)))

/-- Literal pullback of the native line along the GIVEN continuous base map. -/
abbrev PulledLine := (f : B → QuotientBase (X := X)) *ᵖ (Line (X := X) n)
abbrev PulledTotal := TotalSpace ℂ (PulledLine n f)

def punctured : Set (PulledTotal n f) := {p | p.snd≠0}

/-- The genuine native pullback lift preserves the original fiber element. -/
def liftMap : C(PulledTotal n f,TotalSpace ℂ (Line (X := X) n)) :=
  ⟨Pullback.lift f,Pullback.continuous_lift ℂ (Line n) f⟩

 theorem liftMap_mapsTo : MapsTo (liftMap n f) (punctured n f)
    (OrbitLineEulerPullback.puncturedTotal n) := fun _ h => h

/-- The SAME literal pullback line has its actual continuous zero section. -/
def zeroMap : C(B,PulledTotal n f) :=
  ⟨Bundle.zeroSection ℂ (PulledLine n f),Bundle.Trivialization.continuous_zeroSection ℂ⟩

 theorem liftMap_zero : (liftMap n f).comp (zeroMap n f) =
    (OrbitLineEulerPullback.zeroSectionMap n).comp f := rfl

/-- Actual inclusion of the same original fiber at f(b), with the native
pullback total-space topology. -/
def fiberMap (b : B) : C(Line n (f b),PulledTotal n f) :=
  ⟨fun v => ⟨b,v⟩,Pullback.continuous_totalSpaceMk ℂ (Line n)⟩

 theorem fiberMap_mapsTo (b : B) : MapsTo (fiberMap n f b)
    ({0}ᶜ : Set (Line n (f b))) (punctured n f) := fun _ h => h

variable [CompactSpace (QuotientBase (X := X))]

/-- Constructed integral relative class of the literal pullback line.
The new base B need not be compact; only the source native construction uses
compactness. No global class is supplied as a hypothesis. -/
def thomClass : integralRelativeCohomology 2 (punctured n f) :=
  integralRelativeCohomologyMap 2 (liftMap n f) (liftMap_mapsTo n f)
    (OrbitLineGlobalThomConstruction.thomClass n)

 theorem thomClass_fiber (b : B) :
    integralRelativeCohomologyMap 2 (fiberMap n f b) (fiberMap_mapsTo n f b) (thomClass n f) =
      OrbitLineFiberThom.fiberClass n (f b) := by
  have h := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 (fiberMap n f b)
    (liftMap n f) (fiberMap_mapsTo n f b) (liftMap_mapsTo n f))
    (OrbitLineGlobalThomConstruction.thomClass n)
  exact h.symm.trans (OrbitLineGlobalThomConstruction.thomClass_normalized n (f b))

/-- The integral class is the actual zero-section image of the constructed
relative class of the SAME pullback total space. -/
def integralClass : integralSingularCohomology 2 B :=
  integralSingularCohomologyMap 2 (zeroMap n f)
    (integralRelativeToAbsoluteCohomology 2 (punctured n f) (thomClass n f))

/-- The genuine zero-section square identifies that class with original
integral-cohomology pullback along the given base map. -/
theorem integralClass_eq_pullback : integralClass n f =
    integralSingularCohomologyMap 2 f (OrbitLineConstructedEulerClass.eulerClass n) := by
  have h := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    (liftMap n f) (liftMap_mapsTo n f)) (OrbitLineGlobalThomConstruction.thomClass n)
  simp only [LinearMap.comp_apply] at h
  unfold integralClass thomClass
  rw [h,← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,liftMap_zero,
    integralSingularCohomologyMap_comp,LinearMap.comp_apply]
  rfl

end IndexTheory.Index.NativePullbackIntegralClass
#lint- only unusedArguments simpNF checkType synTaut
