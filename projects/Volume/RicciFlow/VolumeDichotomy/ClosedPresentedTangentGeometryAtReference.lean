/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceCovers
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceShrinker
import RicciFlow.VolumeDichotomy.ClosedTangentPresentedExistence

/-! # Reference-slice geometry on an already presented interior tangent -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- At the tangent determined by the original rescalings, reduce the frozen
geometric conclusion to the metric soliton and its reference-slice data.
The required entropy floor is exactly the one in the tangent presentation. -/
def ClosedInteriorPresentedTangent.geometry_of_reference_slice
    {h b L : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h}
    {hb : b < h} {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    (X : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z L)
    (hsol : IsMetricSoliton (tangentNegativeFlow X.tangent) (tangentNegativeConjugate X.tangent))
    (s₀ : X.tangent.times) (hs₀ : (s₀ : ℝ) < 0)
    (hcov : MetricSingularSpatialCovers 4 (X.tangent.flow.Slice s₀))
    (hshr : (∀ x : X.tangent.flow.Slice s₀, IsMetricRegularPoint 4 x) →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (X.tangent.flow.Slice s₀)))
    (hreg : ∀ s : X.tangent.times, (s : ℝ) < 0 →
      ∀ x : X.tangent.flow.Slice s, IsMetricRegularPoint 4 x → X.tangent.flow.IsRegularPoint ⟨s,x⟩)
    (hdetect : ∀ s : X.tangent.times, (s : ℝ) < 0 →
      ∀ R : ShrinkerSliceRealization (I := 𝓡 4) (X.tangent.flow.Slice s),
        isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
          R.model.metric R.potential R.sigma →
          Q.flow.IsRegularPoint (closedLimitInteriorPole Q full hb z)) :
    ClosedLimitTangentGeometry (E := E) (N := N) Q full hb z where
  tangent := X.tangent
  scale := X.scale
  scale_nonzero := X.scale_nonzero
  scale_tendsto := X.scale_tendsto
  isTangent := X.isTangent
  all_times := X.all_times
  soliton := hsol
  spatial_covers := tangentSpatialMinkowskiCoverStatement_of_reference X.tangent 4 hsol s₀ hs₀ hcov
  closed_presentation := ⟨L,⟨X.presentation⟩⟩
  regular_spacetime := hreg
  shrinking_slice := closedTangent_shrinking_slices_of_regular_reference X.tangent hsol s₀ hs₀ hshr
  gaussian_detects_regular := hdetect

end RicciFlow.VolumeDichotomy
