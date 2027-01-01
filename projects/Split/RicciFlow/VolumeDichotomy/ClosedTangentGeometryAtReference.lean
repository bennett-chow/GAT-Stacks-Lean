/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentDiagonalPresentation
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceCovers
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceShrinker

/-! # Geometric inputs at one negative time of the chosen tangent

The selected closed-source presentation supplies the same entropy floor on
all interior rescalings. Intrinsic metric regularity, spatial covers, and
the conditional smooth shrinking realization are compared on the actual
slices of the native metric soliton.
-/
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
  [IsManifold 𝓘(ℝ,E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Construct the original tangent-geometry object at the specified pole.
The caller supplies the intrinsic covers and conditional shrinking
realization only on the reference slice. Gaussian detection applies at the
original pole, and the implication from metric to spacetime regularity
retains its full geometric meaning. -/
def ClosedNoncollapsedLimitPresentation.tangentGeometry_of_reference_slice
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0,by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0:ℝ))) (scale : ℕ → ℝ≥0) [hsnz : ∀ n, NeZero (scale n)]
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (hT : (closedLimitInteriorPast Q full hb).IsTangentFlowAlong ⟨0,by simp⟩ z T scale)
    (hall : T.times = Iic (0:ℝ))
    (hsol : IsMetricSoliton (tangentNegativeFlow T) (tangentNegativeConjugate T))
    (s₀ : T.times) (hs₀ : (s₀:ℝ) < 0)
    (hcov : MetricSingularSpatialCovers 4 (T.flow.Slice s₀))
    (hshr : (∀ x : T.flow.Slice s₀, IsMetricRegularPoint 4 x) →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice s₀)))
    (hreg : ∀ s : T.times, (s:ℝ) < 0 →
      ∀ x : T.flow.Slice s, IsMetricRegularPoint 4 x → T.flow.IsRegularPoint ⟨s,x⟩)
    (hdetect : ∀ s : T.times, (s:ℝ) < 0 →
      ∀ R : ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice s),
        isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
          R.model.metric R.potential R.sigma →
          Q.flow.IsRegularPoint (closedLimitInteriorPole Q full hb z)) :
    ClosedLimitTangentGeometry (E := E) (N := N) Q full hb z where
  tangent := T
  scale := scale
  scale_nonzero := hsnz
  scale_tendsto := hscale
  isTangent := hT
  all_times := hall
  soliton := hsol
  spatial_covers := tangentSpatialMinkowskiCoverStatement_of_reference T 4 hsol s₀ hs₀ hcov
  closed_presentation := ⟨L,P.chosen_tangent_closed_presentation hN hH full hb z T scale hT⟩
  regular_spacetime := hreg
  shrinking_slice := closedTangent_shrinking_slices_of_regular_reference T hsol s₀ hs₀ hshr
  gaussian_detects_regular := hdetect

end RicciFlow.VolumeDichotomy
