import IndexTheory.Index.HopfNativeCoordinateSection
import IndexTheory.Index.HopfProjectiveLineSectionCoordinate
import IndexTheory.Index.OrbitLineSectionChartFormula
import Mathlib.Tactic.Linter

/-! Calibrate the constructed integral weight-one class on the original CP¹
carrier against its previously fixed local complex orientation and homology
class. The varying normalization of the principal section is retained. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HopfProjectiveLineCalibration

open Set Topology Bundle DifferentialGeometry.Topology
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
open OrbitPrincipalFiber OrbitAssociatedLine HopfProjectiveLineClass
open HopfNativeCoordinateSection HopfProjectiveLineSectionCoordinate
open ComplexLocalThomClass

local instance sphereFree : IsCancelSMul Circle (UnitSphere (ℂ × ℂ)) :=
  SphereOrbitPrincipalBundle.freeAction
local instance sphereBundle : FiberBundle Circle (Fiber (X := UnitSphere (ℂ × ℂ))) :=
  SphereOrbitPrincipalBundle.fiberBundle
local instance spherePrincipal : Bundle.IsPrincipalBundle (Fiber (X := UnitSphere (ℂ × ℂ))) :=
  SphereOrbitPrincipalBundle.principalBundle
local instance sphereCompact : CompactSpace (QuotientBase (X := UnitSphere (ℂ × ℂ))) :=
  SphereOrbitPrincipalBundle.compactQuotient

abbrev firstNativeChart := NativeSphereHopfCharts.nativeChart firstCoordinate

def chartLift : C(ℂ, firstNativeChart.baseSet) :=
  ⟨fun z => ⟨NativeSphereHopfCharts.baseMap (localChart z),
      (NativeSphereHopfCharts.mem_nativeChart firstCoordinate (localChart z)).mpr
        (localChart_mem_first z)⟩,
    (NativeSphereHopfCharts.baseMap.continuous.comp localChart.continuous).subtype_mk _⟩

theorem chartLift_mapsTo : MapsTo chartLift puncturedPlane
    (OrbitLineSectionChartFormula.nonzeroChart 1 nativeSection firstNativeChart) :=
  fun _ hz => baseMap_mapsTo (localChart_mapsTo_punctured hz)

theorem scalarCoordinate_comp :
    (OrbitLineSectionChartFormula.scalarCoordinate 1 nativeSection continuous_nativeSection
      firstNativeChart).comp chartLift = scalarSection := by
  ext z
  rw [ContinuousMap.comp_apply, OrbitLineSectionChartFormula.scalarCoordinate_apply]
  change secondCoordinate
    ((NativeSphereHopfCharts.nativeChart firstCoordinate).principalSection
      (NativeSphereHopfCharts.baseMap (localChart z))).val.val =
    secondCoordinate (phaseSection z).val
  rw [NativeSphereHopfCharts.principalSection_hopf firstCoordinate (localChart z)
    (localChart_mem_first z)]
  rfl

/-- The actual zero-locus class has the fixed local complex normalization. -/
theorem relativeClass_pullback :
    integralRelativeCohomologyMap 2 localChart localChart_mapsTo_punctured relativeClass =
      normalizedClass := by
  let c := OrbitLineSectionEulerLocalization.localizedClass 1 nativeSection
    continuous_nativeSection
  let b := singularSubspaceInclusion firstNativeChart.baseSet
  have hb : MapsTo b
      (OrbitLineSectionChartFormula.nonzeroChart 1 nativeSection firstNativeChart)
      (OrbitLineSectionEulerLocalization.zeroLocus 1 nativeSection)ᶜ := fun _ h => h
  have h₁ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 localChart
    NativeSphereHopfCharts.baseMap localChart_mapsTo_punctured baseMap_mapsTo) c
  have h₂ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 chartLift b
    chartLift_mapsTo hb) c
  have h := h₁.symm.trans h₂
  change integralRelativeCohomologyMap 2 localChart localChart_mapsTo_punctured relativeClass =
    integralRelativeCohomologyMap 2 chartLift chartLift_mapsTo
      (integralRelativeCohomologyMap 2 b hb c) at h
  rw [OrbitLineSectionChartFormula.localizedClass_chart_formula] at h
  have hc := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 chartLift
    (OrbitLineSectionChartFormula.scalarCoordinate 1 nativeSection continuous_nativeSection
      firstNativeChart) chartLift_mapsTo
    (OrbitLineSectionChartFormula.scalarCoordinate_mapsTo 1 nativeSection
      continuous_nativeSection firstNativeChart)) normalizedClass
  have hn : integralRelativeCohomologyMap 2
      ((OrbitLineSectionChartFormula.scalarCoordinate 1 nativeSection continuous_nativeSection
        firstNativeChart).comp chartLift)
      ((OrbitLineSectionChartFormula.scalarCoordinate_mapsTo 1 nativeSection
        continuous_nativeSection firstNativeChart).comp chartLift_mapsTo) normalizedClass =
      normalizedClass := by
    simpa only [scalarCoordinate_comp] using scalarSection_normalized
  exact h.trans (hc.symm.trans hn)

theorem relativeClass_eq : relativeClass = relativeHyperplaneClass := by
  apply localExcisionEquiv.injective
  exact relativeClass_pullback.trans relativeHyperplaneClass_pullback.symm

/-- Exact integral calibration on the original Hopf carrier; no sign or
generator is chosen anew. -/
theorem projectiveClass_eq_hyperplaneClass :
    OriginalHopfClassNaturality.projectiveClass (E := ℂ × ℂ) 1 = hyperplaneClass := by
  rw [← relativeClass_absolute, relativeClass_eq]
  rfl

end IndexTheory.Index.HopfProjectiveLineCalibration

#lint- only unusedArguments simpNF checkType synTaut
