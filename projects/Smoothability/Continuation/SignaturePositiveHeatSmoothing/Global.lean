import Continuation.SignaturePositiveHeatSmoothing.Regularity
import Continuation.SignatureSmoothTensorRepresentation.Global

/-! A global smooth ordinary two-form representing the original positive-time heat image. -/
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- At any positive time the original heat evolution of arbitrary alternating L² initial
data is represented by an ordinary smooth global two-form. -/
theorem exists_smoothForm_twoFormHeatSemigroup (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      twoFormHeatSemigroup g o t f := by
  apply exists_smoothForm_of_all_local_smooth_observations
  intro a K hK ha Ω V hΩ hV hVΩ Q
  exact exists_smooth_twoFormHeatSemigroup_observation g o a hK ha Ω hΩ t ht f V hV hVΩ Q

end IndexTheory.Analysis
