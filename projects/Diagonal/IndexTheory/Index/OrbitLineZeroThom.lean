import IndexTheory.Index.OrbitLineLocalThom
import IndexTheory.Index.OrbitLineZeroTrivialization
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CohomologyVanishing

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineZeroThom
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology ComplexLocalThomClass
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Actual native total space of the zero-character line; no chosen section of
its principal bundle enters the global trivialization. -/
abbrev NativeTotal := TotalSpace ℂ (Line (X := X) 0)

def coordinate : C(NativeTotal (X := X),ℂ) :=
  ⟨fun p => OrbitLineZeroTrivialization.zeroEquiv p.proj p.snd,
    continuous_snd.comp OrbitLineZeroTrivialization.continuous_totalEquiv⟩

def puncturedTotal : Set (NativeTotal (X := X)) := {p | p.snd≠0}

theorem coordinate_mapsTo : MapsTo (coordinate (X := X)) puncturedTotal puncturedPlane := by
  intro p hp h
  apply hp
  exact (OrbitLineZeroTrivialization.zeroEquiv p.proj).injective
    (h.trans (map_zero (OrbitLineZeroTrivialization.zeroEquiv p.proj)).symm)

/-- A genuine GLOBAL relative integral H² class on the actual zero-character
line. The arbitrary-weight global gluing problem remains separate. -/
def thomClass : integralRelativeCohomology 2 (puncturedTotal (X := X)) :=
  integralRelativeCohomologyMap 2 coordinate coordinate_mapsTo normalizedClass

def fiberInclusion (q : QuotientBase (X := X)) : C(Line 0 q,NativeTotal (X := X)) :=
  ⟨fun s => ⟨q,s⟩,FiberBundle.continuous_totalSpaceMk ℂ (Line 0) q⟩

theorem fiberInclusion_mapsTo (q : QuotientBase (X := X)) :
    MapsTo (fiberInclusion q) ({0}ᶜ : Set (Line 0 q)) puncturedTotal := fun _ hs => hs

/-- Every actual fiber of this global class has the SAME normalized generator. -/
theorem thomClass_restrict_fiber (q : QuotientBase (X := X)) :
    integralRelativeCohomologyMap 2 (fiberInclusion q) (fiberInclusion_mapsTo q)
      thomClass=fiberClass 0 q := by
  have hc : (coordinate (X := X)).comp (fiberInclusion q)=
      toContinuousMap (evaluation 0 q ⟨q.out,Quotient.out_eq q⟩) := rfl
  have h := integralRelativeCohomologyMap_comp 2 (fiberInclusion q)
    coordinate (fiberInclusion_mapsTo q) coordinate_mapsTo
  have hv := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply] at hv
  simpa only [thomClass,fiberClass,evaluationPullback,hc] using hv.symm

theorem thomClass_ne_zero (q : QuotientBase (X := X)) : thomClass (X := X)≠0 := by
  intro h
  have hr := thomClass_restrict_fiber q
  rw [h,map_zero] at hr
  exact fiberClass_ne_zero 0 q hr.symm

variable (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e]

def chartInclusion : C(OrbitLineLocalThom.ChartTotal 0 e,NativeTotal (X := X)) :=
  ⟨Subtype.val,continuous_subtype_val⟩

omit [MemTrivializationAtlas e] in
theorem chartInclusion_mapsTo :
    MapsTo (chartInclusion e) (OrbitLineLocalThom.puncturedChart 0 e) puncturedTotal :=
  fun _ hs => hs

/-- This actual global zero-weight class restricts to the WHOLE native chart
class, not merely its fiber values. No general-weight gluing is asserted. -/
theorem thomClass_restrict_chart :
    integralRelativeCohomologyMap 2 (chartInclusion e) (chartInclusion_mapsTo e)
      thomClass=OrbitLineLocalThom.localClass 0 e := by
  have hc : (coordinate (X := X)).comp (chartInclusion e)=
      OrbitLineLocalThom.coordinate 0 e := by
    ext p
    exact OrbitLineZeroTrivialization.zeroEquiv_apply p.val.proj p.val.snd
      (e.principalSection p.val.proj)
  have h := integralRelativeCohomologyMap_comp 2 (chartInclusion e)
    coordinate (chartInclusion_mapsTo e) coordinate_mapsTo
  have hv := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply] at hv
  simpa only [thomClass,OrbitLineLocalThom.localClass,hc] using hv.symm

omit [MemTrivializationAtlas e] in
/-- The image of this genuine relative class in absolute integral cohomology
is zero, by actual naturality and the contractibility of the complex plane.
This does not define the integral first Chern class of a general line. -/
theorem thomClass_absolute_zero :
    integralRelativeToAbsoluteCohomology 2 (puncturedTotal (X := X)) thomClass=0 := by
  let := integralSingularCohomology_subsingleton_of_contractibleSpace ℂ 2 (by decide)
  have h := integralRelativeToAbsoluteCohomology_natural 2
    (coordinate (X := X)) coordinate_mapsTo
  have hv := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at hv
  change integralRelativeToAbsoluteCohomology 2 puncturedTotal thomClass=_ at hv
  rw [Subsingleton.elim (integralRelativeToAbsoluteCohomology 2 puncturedPlane normalizedClass) 0,
    map_zero] at hv
  exact hv

end IndexTheory.Index.OrbitLineZeroThom
#lint- only unusedArguments simpNF synTaut
