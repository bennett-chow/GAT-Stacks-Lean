import IndexTheory.Index.NativeSphereHopfCharts
import IndexTheory.Index.OriginalHopfClassNaturality
import IndexTheory.Index.OrbitLineEquivariantSections
import IndexTheory.Index.OrbitLineSectionEulerLocalization
import Mathlib.Tactic.Linter

/-! The actual weight-one second-coordinate section on the native sphere
quotient, its original Hopf pullback, and its relative class at infinity. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.HopfNativeCoordinateSection

open Set Topology Bundle DifferentialGeometry.Topology
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
open OrbitPrincipalFiber OrbitAssociatedLine HopfProjectiveLineClass

local instance sphereFree : IsCancelSMul Circle (UnitSphere (ℂ × ℂ)) :=
  SphereOrbitPrincipalBundle.freeAction
local instance sphereBundle : FiberBundle Circle (Fiber (X := UnitSphere (ℂ × ℂ))) :=
  SphereOrbitPrincipalBundle.fiberBundle
local instance spherePrincipal : Bundle.IsPrincipalBundle (Fiber (X := UnitSphere (ℂ × ℂ))) :=
  SphereOrbitPrincipalBundle.principalBundle
local instance sphereCompact : CompactSpace (QuotientBase (X := UnitSphere (ℂ × ℂ))) :=
  SphereOrbitPrincipalBundle.compactQuotient

def coordinate : C(UnitSphere (ℂ × ℂ), ℂ) :=
  SphereOrbitPrincipalBundle.coordinate secondCoordinate

theorem coordinate_equivariant (z : Circle) (x : UnitSphere (ℂ × ℂ)) :
    coordinate (z • x) = (z : ℂ) ^ (1 : ℤ) * coordinate x := by
  rw [zpow_one]
  exact SphereOrbitPrincipalBundle.coordinate_equivariant secondCoordinate z x

def nativeSection (q : QuotientBase (X := UnitSphere (ℂ × ℂ))) : Line 1 q :=
  OrbitLineEquivariantSections.sectionValue 1 coordinate coordinate_equivariant q

theorem continuous_nativeSection :
    Continuous (fun q => (⟨q, nativeSection q⟩ :
      TotalSpace ℂ (Line (X := UnitSphere (ℂ × ℂ)) 1))) :=
  OrbitLineEquivariantSections.continuous_sectionValue 1 coordinate
    coordinate_equivariant coordinate.continuous

/-- This is the original accepted Hopf line, not a newly selected carrier. -/
theorem pullback_nativeSection (p : ProjectiveLine) :
    HopfRestriction.linePullback (ContinuousMap.id (UnitSphere (ℂ × ℂ)))
      (fun _ _ => rfl) 1 p (nativeSection (NativeSphereHopfCharts.baseMap p)) =
      HopfHyperplane.dualHopfSection secondCoordinate p := by
  ext x
  exact HopfRestriction.linePullback_apply
    (ContinuousMap.id (UnitSphere (ℂ × ℂ))) (fun _ _ => rfl) 1 p
    (nativeSection (NativeSphereHopfCharts.baseMap p)) x

theorem nativeSection_zero_iff (p : ProjectiveLine) :
    nativeSection (NativeSphereHopfCharts.baseMap p) = 0 ↔ p = infinity := by
  have h := (HopfRestriction.linePullback
    (ContinuousMap.id (UnitSphere (ℂ × ℂ))) (fun _ _ => rfl) 1 p).map_eq_zero_iff
    (x := nativeSection (NativeSphereHopfCharts.baseMap p))
  rw [pullback_nativeSection, secondSection_zero_iff] at h
  exact h.symm

theorem baseMap_mapsTo :
    MapsTo (NativeSphereHopfCharts.baseMap (E := ℂ × ℂ)) hyperplaneComplement
      (OrbitLineSectionEulerLocalization.zeroLocus 1 nativeSection)ᶜ := by
  intro p hp
  change nativeSection (NativeSphereHopfCharts.baseMap p) ≠ 0
  exact fun hz => hp ((nativeSection_zero_iff p).mp hz)

/-- Pull the actual zero-locus class back to the original projective plane
pair (CP¹, CP¹ minus infinity). No relative class is supplied as a premise. -/
def relativeClass : integralRelativeCohomology 2 hyperplaneComplement :=
  integralRelativeCohomologyMap 2 NativeSphereHopfCharts.baseMap baseMap_mapsTo
    (OrbitLineSectionEulerLocalization.localizedClass 1 nativeSection continuous_nativeSection)

theorem relativeClass_absolute :
    integralRelativeToAbsoluteCohomology 2 hyperplaneComplement relativeClass =
      OriginalHopfClassNaturality.projectiveClass (E := ℂ × ℂ) 1 := by
  have h := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    NativeSphereHopfCharts.baseMap baseMap_mapsTo)
    (OrbitLineSectionEulerLocalization.localizedClass 1 nativeSection continuous_nativeSection)
  simp only [LinearMap.comp_apply,
    OrbitLineSectionEulerLocalization.localizedClass_absolute] at h
  exact h.trans (OriginalHopfConstructedClass.integralClass_eq_pullback
    (ContinuousMap.id (UnitSphere (ℂ × ℂ))) (fun _ _ => rfl) 1).symm

end IndexTheory.Index.HopfNativeCoordinateSection

#lint- only unusedArguments simpNF checkType synTaut
