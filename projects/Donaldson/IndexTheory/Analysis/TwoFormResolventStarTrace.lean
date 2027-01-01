import IndexTheory.Analysis.TwoFormResolventEigenspaceEquiv
import IndexTheory.Analysis.MetricHodgeStarL2
import IndexTheory.Hodge.HodgeLaplacianEigenspaceTrace

/-! # Hodge-star trace on the actual completed resolvent eigenspaces -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- The Hodge-star involution on an actual completed resolvent eigenspace,
transported through its canonical smooth differential realization. -/
def metricHodgeStarResolventEigenspaceTwoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0) :
    eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ ≃ₗ[ℝ]
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ :=
  (hodgeTwoFormResolventEigenspaceEquiv g o hμ).symm.trans
    ((metricHodgeStarEigenspaceTwoForm g o
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).trans
        (hodgeTwoFormResolventEigenspaceEquiv g o hμ))

/-- This restriction is the actual completed geometric Hodge star. -/
@[simp] theorem metricHodgeStarResolventEigenspaceTwoForm_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (f : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    (metricHodgeStarResolventEigenspaceTwoForm g o hμ f :
      (tensorL2AlternatingProjection g 2).range) = metricHodgeStarTwoFormL2 g o f := by
  change (hodgeTwoFormResolventEigenspaceEquiv g o hμ
    (metricHodgeStarEigenspaceTwoForm g o _
      ((hodgeTwoFormResolventEigenspaceEquiv g o hμ).symm f)) :
        (tensorL2AlternatingProjection g 2).range) = _
  rw [hodgeTwoFormResolventEigenspaceEquiv_apply_coe,
    metricHodgeStarEigenspaceTwoForm_coe, ← metricHodgeStarTwoFormL2_smoothForm,
    hodgeTwoFormResolventEigenspaceEquiv_symm_toL2]

/-- The finite completed eigenspace trace equals the trace on the actual
smooth differential eigenspace. -/
theorem metricHodgeStarResolventEigenspaceTwoForm_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0) :
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
      (metricHodgeStarResolventEigenspaceTwoForm g o hμ).toLinearMap =
    LinearMap.trace ℝ (eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)))
      (metricHodgeStarEigenspaceTwoForm g o
        (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).toLinearMap := by
  exact LinearMap.trace_conj'
    (metricHodgeStarEigenspaceTwoForm g o
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).toLinearMap
    (hodgeTwoFormResolventEigenspaceEquiv g o hμ)

/-- Each nonzero differential eigenvalue contributes zero Hodge-star trace
in the actual completed spectrum. -/
theorem metricHodgeStarResolventEigenspaceTwoForm_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (hrate : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≠ 0) :
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
      (metricHodgeStarResolventEigenspaceTwoForm g o hμ).toLinearMap = 0 := by
  rw [metricHodgeStarResolventEigenspaceTwoForm_trace]
  exact metricHodgeStarEigenspaceTwoForm_trace_eq_zero g o _ hrate

end IndexTheory.Analysis
