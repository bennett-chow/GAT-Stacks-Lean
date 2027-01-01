import IndexTheory.Index.ActualMetricExteriorChart4
import IndexTheory.Index.OneTwoWedgeFlux4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualMetricFormCoordinates4
open Bundle DifferentialGeometry DifferentialForm Filter Set
open Spin4 ActualExteriorChart4 ActualMetricExteriorChart4 OneTwoWedgeFlux4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual fixed-chart alternating forms evaluated on actual metric directions
are the original tangent evaluations, in every degree. -/
theorem coordinateForm_metricDirections {k : ℕ}
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (γ : DifferentialForm I M k) (z : R4)
    (hz : z ∈ (extChartAt I a).target) (v : Fin k → Fin 4) :
    coordinateForm a γ z (fun j => chartMetricDirections4 g q a z (v j)) =
      γ ((extChartAt I a).symm z)
        (fun j => ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single (v j) 1)) := by
  simp only [coordinateForm,continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def]
  congr 1
  funext j
  simpa only [(extChartAt I a).right_inv hz] using
    chartMetricDirection_symmL g q a ((extChartAt I a).symm z)
      ((extChartAt I a).map_target hz) (v j)

/-- The actual three-form flux coefficients are preserved by the fixed chart
transport; this is a pointwise equality on its entire open target. -/
theorem fluxCoordinates_metricDirections
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (γ : DifferentialForm I M 3) (z : R4)
    (hz : z ∈ (extChartAt I a).target) :
    fluxCoordinates (coordinateForm a γ z) (chartMetricDirections4 g q a z) =
      fluxCoordinates (γ ((extChartAt I a).symm z))
        (fun j => ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single j 1)) := by
  have he (i j k : Fin 4) :
      coordinateForm a γ z ![chartMetricDirections4 g q a z i,
        chartMetricDirections4 g q a z j,chartMetricDirections4 g q a z k] =
      γ ((extChartAt I a).symm z)
        ![((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1),
          ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1),
          ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1)] := by
    convert coordinateForm_metricDirections g q a γ z hz ![i,j,k] using 1 <;>
      congr 1 <;> ext n <;> fin_cases n <;> rfl
  ext i
  fin_cases i
  · exact he 1 2 3
  · exact congrArg Neg.neg (he 0 2 3)
  · exact he 0 1 3
  · exact congrArg Neg.neg (he 0 1 2)
end IndexTheory.Index.ActualMetricFormCoordinates4
#print axioms IndexTheory.Index.ActualMetricFormCoordinates4.fluxCoordinates_metricDirections
#lint- only unusedArguments simpNF synTaut
