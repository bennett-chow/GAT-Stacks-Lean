import Continuation.SignatureNativeHeatSummability.Native
import Continuation.SignatureBoundedSmoothObservation.Evaluation
import Continuation.SignaturePositiveHeatSmoothing.Global

/-! Absolute summability of the heat weights of the original two-form Hodge realization. -/
noncomputable section
open DifferentialGeometry Module.End
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- For every positive time, the native two-form heat spectrum, counted with eigenvalue
multiplicity, has summable exponential weights. -/
theorem summable_twoFormHeat_weights (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    Summable (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)) := by
  apply summable_twoFormHeat_weights_of_scalar_evaluation g o t ht
  exact exists_bounded_smooth_observation g (twoFormHeatSemigroup g o (t / 2))
    (exists_smoothForm_twoFormHeatSemigroup g o (half_pos ht))

end IndexTheory.Analysis
