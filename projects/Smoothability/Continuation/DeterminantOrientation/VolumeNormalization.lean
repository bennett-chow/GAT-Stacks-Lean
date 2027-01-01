import Continuation.DeterminantOrientation.CoframeOrientation
import Continuation.DeterminantOrientation.Donor.MetricVolumeFiber

/-! The original numerical theorem's positive metric-volume input for induced Spin geometry. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
open IndexTheory IndexTheory.Index
namespace Smoothability.SpinSpinCCompatibility
local notation "V4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The unchanged donor metric volume evaluates to one on the original actual coframe basis. -/
theorem metricVolumeFormAt_metricCoframeBasis (a x : M) (hx : x ∈ c.cover a) :
    metricVolumeFormAt s.metric s.manifoldOrientation x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis s.metric
        (metricCoframe c a x)) = 1 := by
  apply metricVolumeFormAt_apply_basis
  · exact metricCoframeBasis_inner (EuclideanSpace.basisFun (Fin 4) ℝ) s.metric
      (metricCoframe c a x)
  · exact metricCoframeBasis_orientation c a x hx

/-- The exact `hvol` expression in IntegralNaturalIndex4, on the actual induced cocycle. -/
theorem spinCCocycle_metricVolume_normalization :
    ∀ a, ∀ x ∈ (spinCCocycle c).baseSet a,
      metricVolumeFormAt s.metric s.manifoldOrientation x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis s.metric
          (metricCoframe c a x)) = 1 := by
  intro a x hx
  exact metricVolumeFormAt_metricCoframeBasis c a x hx

end Smoothability.SpinSpinCCompatibility
