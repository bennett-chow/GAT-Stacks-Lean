import IndexTheory.Index.ActualMetricFormCoordinates4
import IndexTheory.Index.PhysicalFluxFrameIdentity4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalFluxChartCoordinates4
open ComplexTwoFormContraction4 PhysicalHodgeStarL2 SmoothRealCovectorSharp4 PhysicalExteriorFlux4
open ActualExteriorChart4 ActualMetricFormCoordinates4 PhysicalFluxFrameIdentity4 StarContractionFlux4 OneTwoWedgeFlux4 PhysicalExteriorWedgeEnergy4 ActualExteriorSquarePrimitive4

open MetricComplexTwoForm4 MetricTwoFormRange4 MetricComplexCotangent
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- The actual primitive's chart flux is the actual global vector's metric
coefficient function throughout the containing spin chart. -/
theorem actual_flux_chart_coordinates
    (α : SmoothRealOneForm (I := I) (M := M)) (k₀ : ι) (a : M) (z : R4)
    (hz : z ∈ (extChartAt I a).target) (hk : (extChartAt I a).symm z ∈ C.baseSet k₀) :
    fluxCoordinates (coordinateForm a (exactExteriorPrimitive α) z)
      (chartMetricDirections4 g (q k₀) a z) =
    fun j => ((q k₀ ((extChartAt I a).symm z)).toContinuousLinearEquiv g)
      (fluxSection C g q hm hq Q α ((extChartAt I a).symm z)) j := by
  rw [fluxCoordinates_metricDirections g (q k₀) a (exactExteriorPrimitive α) z hz]
  exact (fluxSection_coordinates C g q hm hq Q α k₀ ((extChartAt I a).symm z) hk).symm

/-- The same actual coordinate equality holds on a neighborhood before any
ordinary derivative is taken. Selected cover indices are never differentiated. -/
theorem actual_flux_chart_eventuallyEq [I.Boundaryless]
    (α : SmoothRealOneForm (I := I) (M := M)) (k₀ : ι) (a : M) (z : R4)
    (hz : z ∈ (extChartAt I a).target) (hk : (extChartAt I a).symm z ∈ C.baseSet k₀) :
    (fun y => fluxCoordinates (coordinateForm a (exactExteriorPrimitive α) y)
      (chartMetricDirections4 g (q k₀) a y)) =ᶠ[𝓝 z]
    (fun y j => ((q k₀ ((extChartAt I a).symm y)).toContinuousLinearEquiv g)
      (fluxSection C g q hm hq Q α ((extChartAt I a).symm y)) j) := by
  have ht := (isOpen_extChartAt_target a).mem_nhds hz
  have hc := (continuousOn_extChartAt_symm a).continuousAt ht
  have hn := hc.preimage_mem_nhds ((C.isOpen_baseSet k₀).mem_nhds hk)
  filter_upwards [ht,hn] with y hy hky
  exact actual_flux_chart_coordinates C g q hm hq Q α k₀ a y hy hky
end IndexTheory.Index.PhysicalFluxChartCoordinates4
#print axioms IndexTheory.Index.PhysicalFluxChartCoordinates4.actual_flux_chart_eventuallyEq
#lint- only unusedArguments simpNF synTaut
