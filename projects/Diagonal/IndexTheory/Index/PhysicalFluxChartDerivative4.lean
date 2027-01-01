import IndexTheory.Index.PhysicalFluxChartCoordinates4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import IndexTheory.Index.SpinCBundleSquareTransport4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalFluxChartDerivative4
open ComplexTwoFormContraction4 PhysicalHodgeStarL2 SmoothRealCovectorSharp4 PhysicalExteriorFlux4
open PhysicalFluxChartCoordinates4 Spin4.BundleCliffordCompatibility4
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

/-- Differentiating the whole-neighborhood physical flux identity yields the
actual manifold derivative of the global flux coefficient in the same frame. -/
theorem actual_flux_chart_fderiv [I.Boundaryless]
    (α : SmoothRealOneForm (I := I) (M := M)) (k₀ : ι) (a : M) (z : R4)
    (hz : z ∈ (extChartAt I a).target) (hk : (extChartAt I a).symm z ∈ C.baseSet k₀)
    (i j : Fin 4) :
    fderiv ℝ
      (fun y => fluxCoordinates (coordinateForm a (exactExteriorPrimitive α) y)
        (chartMetricDirections4 g (q k₀) a y) j) z
      (chartMetricDirections4 g (q k₀) a z i) =
    mvfderiv I (fun y => ((q k₀ y).toContinuousLinearEquiv g
      (fluxSection C g q hm hq Q α y)) j) ((extChartAt I a).symm z)
      (((q k₀ ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single i 1)) := by
  have he := (actual_flux_chart_eventuallyEq C g q hm hq Q α k₀ a z hz hk).mono
    (fun y hy => congrArg (fun v : Fin 4 → ℝ => v j) hy)
  rw [Filter.EventuallyEq.fderiv_eq he]
  have hc := contMDiffAt_metricCoframe_section g (q k₀) (C.isOpen_baseSet k₀)
    (hq k₀) hk ((fluxSection C g q hm hq Q α).contMDiff ((extChartAt I a).symm z))
  have hs := ((EuclideanSpace.proj j).contDiff.contMDiff.contMDiffAt.comp
    ((extChartAt I a).symm z) hc).mdifferentiableAt (by simp)
  exact Spin4.BundleSquareTransport4.fderiv_inverseChart_metricFrame
    g (q k₀) a hz hs (EuclideanSpace.single i 1)
end IndexTheory.Index.PhysicalFluxChartDerivative4
#print axioms IndexTheory.Index.PhysicalFluxChartDerivative4.actual_flux_chart_fderiv
#lint- only unusedArguments simpNF synTaut
