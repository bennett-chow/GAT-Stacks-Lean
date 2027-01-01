import Continuation.DeterminantOrientation.VolumeNormalization
import Continuation.DeterminantOrientation.All
import Continuation.DeterminantTransgression.Consumer

/-! Source-only consumer for the actual orientation and exact donor volume input. -/
noncomputable section
open Smoothability Smoothability.SpinSpinCCompatibility IndexTheory IndexTheory.Index
open scoped Manifold ContDiff
example {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (s : TangentSpinLift I M) (c : s.SmoothFrameLiftCover) :
    (∀ x, s.manifoldOrientation.orientation x = s.orientation x) ∧
    (∀ a, ∀ x ∈ (spinCCocycle c).baseSet a,
      metricVolumeFormAt s.metric s.manifoldOrientation x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis s.metric
          (metricCoframe c a x)) = 1) :=
  ⟨fun _ => rfl, spinCCocycle_metricVolume_normalization c⟩
