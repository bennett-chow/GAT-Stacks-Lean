import Continuation.SignatureCompletedStar.Eigenspaces
import Continuation.SignatureCompletedStar.Star
import Continuation.SignatureSpectralStar.SmoothTrace
import Continuation.SignatureHodgeSpectrum.Spectrum

/-! The Hodge-star trace on the native, finite-dimensional completed resolvent eigenspaces. -/
noncomputable section
open DifferentialGeometry Module.End
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- The trace of the actual completed star restriction is the smooth differential trace at
the corresponding unshifted rate. The intertwiner uses the original L² inclusion. -/
theorem metricHodgeStarResolventEigenspaceTwoForm_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0) :
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
        (metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap =
      LinearMap.trace ℝ (eigenspace (metricHodgeLaplacianTwoForm g o)
        (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)))
        (metricHodgeStarEigenspaceTwoForm g o
          (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).toLinearMap := by
  let rate := μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  let e := hodgeTwoFormResolventEigenspaceEquiv g o hμ
  let S := metricHodgeStarEigenspaceTwoForm g o rate
  have he : e.conj S.toLinearMap =
      (metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (hodgeTwoFormResolventEigenspaceEquiv g o hμ
      (metricHodgeStarEigenspaceTwoForm g o rate
        ((hodgeTwoFormResolventEigenspaceEquiv g o hμ).symm f)) :
          (tensorL2AlternatingProjection g 2).range) = metricHodgeStarTwoFormL2 g o f
    rw [hodgeTwoFormResolventEigenspaceEquiv_apply_coe, metricHodgeStarEigenspaceTwoForm_coe,
      ← metricHodgeStarTwoFormL2_smoothForm, hodgeTwoFormResolventEigenspaceEquiv_symm_toL2]
  exact (congrArg (LinearMap.trace ℝ
    (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) he.symm).trans
    (LinearMap.trace_conj' S.toLinearMap e)

/-- Each completed eigenspace at a nonzero differential Hodge rate has zero Hodge-star trace. -/
theorem metricHodgeStarResolventEigenspaceTwoForm_trace_eq_zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (hrate : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≠ 0) :
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
      (metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap = 0 := by
  rw [metricHodgeStarResolventEigenspaceTwoForm_trace g o hμ]
  exact metricHodgeStarEigenspaceTwoForm_trace_eq_zero g o _ hrate

end IndexTheory.Analysis
