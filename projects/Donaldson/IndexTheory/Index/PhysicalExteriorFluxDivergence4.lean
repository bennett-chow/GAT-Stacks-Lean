import IndexTheory.Index.PhysicalFluxChartDerivative4
import IndexTheory.Index.ActualMetricCartanThreeForm4
import IndexTheory.Index.ActualDivergenceFrameCoefficients4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalExteriorFluxDivergence4
open ComplexTwoFormContraction4 PhysicalHodgeStarL2 SmoothRealCovectorSharp4 PhysicalExteriorFlux4
open PhysicalFluxChartCoordinates4 PhysicalFluxChartDerivative4
open ActualMetricCartanThreeForm4 ActualMetricCartanCoefficients4 ActualDivergenceFrameCoefficients4
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.DifferentialForm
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

/-- The derivative of the actual exact-form primitive is the divergence of
the constructed global physical flux, in every containing spin frame. -/
theorem primitive_derivative_eq_flux_divergence [I.Boundaryless] [T2Space M]
    (α : SmoothRealOneForm (I := I) (M := M)) (k₀ : ι) (x : M)
    (hk : x ∈ C.baseSet k₀) :
    exteriorDerivative (exactExteriorPrimitive α) x
      (fun j => ((q k₀ x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) =
      divergenceG g (fluxSection C g q hm hq Q α) x := by
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hz := (extChartAt I x).map_source hx
  have hleft : (extChartAt I x).symm (extChartAt I x x) = x := (extChartAt I x).left_inv hx
  have hk' : (extChartAt I x).symm (extChartAt I x x) ∈ C.baseSet k₀ := by
    simpa only [(extChartAt I x).left_inv hx] using hk
  have hq' : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q k₀ y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x :=
    fun u => ((hq k₀ u).contMDiffAt ((C.isOpen_baseSet k₀).mem_nhds hk)).of_le (by simp)
  have hq'' : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q k₀ y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      ((extChartAt I x).symm (extChartAt I x x)) := by
    simpa only [(extChartAt I x).left_inv hx] using hq'
  rw [exteriorDerivative_eq_actual_flux_trace g (q k₀) x (exactExteriorPrimitive α) x hx hq',
    divergence_eq_frame_coefficients g (q k₀) (C.isOpen_baseSet k₀) (hq k₀)
      (fluxSection C g q hm hq Q α) x hk, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hd := actual_flux_chart_fderiv C g q hm hq Q α k₀ x _ hz hk' i i
    rw [hleft] at hd
    exact hd
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [actual_chart_coefficients_eq_leviCivita g (q k₀) x _ hz hq'',
      actual_flux_chart_coordinates C g q hm hq Q α k₀ x _ hz hk']
    rw [hleft]
    rfl

/-- Pointwise global identification on the original selected-frame volume
coefficient. No derivative of the selected index is used. -/
theorem actual_primitive_divergence [I.Boundaryless] [T2Space M]
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    exteriorDerivative (exactExteriorPrimitive α) x
      (fun j => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) =
      divergenceG g (fluxSection C g q hm hq Q α) x :=
  primitive_derivative_eq_flux_divergence C g q hm hq Q α (C.indexAt x) x (C.mem_baseSet_at x)
end IndexTheory.Index.PhysicalExteriorFluxDivergence4
#print axioms IndexTheory.Index.PhysicalExteriorFluxDivergence4.actual_primitive_divergence
#lint- only unusedArguments simpNF synTaut
