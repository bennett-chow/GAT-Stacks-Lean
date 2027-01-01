import IndexTheory.Index.ActualMetricCartanCoefficients4
import IndexTheory.Index.ActualMetricExteriorChart4
import IndexTheory.Index.CartanFluxDerivative4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualMetricCartanThreeForm4
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Connection
open Spin4 ActualMetricCartanCoefficients4 ActualMetricExteriorChart4 ActualExteriorChart4
open DifferentialForm OneTwoWedgeFlux4 CartanFluxDerivative4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]

/-- The full exterior derivative of an actual three-form in the actual
metric frame is its flux-coordinate trace plus its genuine Levi-Civita trace.
The torsion and metric premises are discharged from the actual geometry. -/
theorem exteriorDerivative_eq_actual_flux_trace
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (γ : DifferentialForm I M 3) (x : M)
    (hx : x ∈ (extChartAt I a).source)
    (hq : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x) :
    exteriorDerivative γ x
      (fun j => ((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) =
      (∑ i : Fin 4, fderiv ℝ
        (fun z => fluxCoordinates (coordinateForm a γ z) (chartMetricDirections4 g q a z) i)
        (extChartAt I a x) (chartMetricDirections4 g q a (extChartAt I a x) i)) +
      ∑ i : Fin 4, ∑ k : Fin 4,
        chartConnectionCoefficients g q a (extChartAt I a x) i k i *
          fluxCoordinates (coordinateForm a γ (extChartAt I a x))
            (chartMetricDirections4 g q a (extChartAt I a x)) k := by
  have hz := (extChartAt I a).map_source hx
  have hq' : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      ((extChartAt I a).symm (extChartAt I a x)) := by
    simpa only [(extChartAt I a).left_inv hx] using hq
  have hc := exterior_eq_flux_trace (coordinateForm a γ)
    (fun j z => chartMetricDirections4 g q a z j)
    (coordinateForm_differentiable a γ _ hz)
    (differentiable_chartMetricDirection g q a x hx hq)
    (chartConnectionCoefficients g q a (extChartAt I a x))
    (actual_chart_coefficients_skew g q a _ hz hq')
    (actual_chart_frame_bracket g q a _ hz hq')
  have ht := exteriorDerivative_chart_apply a γ x hx
    (chartMetricDirections4 g q a (extChartAt I a x))
  simp only [chartMetricDirection_symmL g q a x hx] at ht
  exact ht.trans hc
end IndexTheory.Index.ActualMetricCartanThreeForm4
#print axioms IndexTheory.Index.ActualMetricCartanThreeForm4.exteriorDerivative_eq_actual_flux_trace
#lint- only unusedArguments simpNF synTaut
