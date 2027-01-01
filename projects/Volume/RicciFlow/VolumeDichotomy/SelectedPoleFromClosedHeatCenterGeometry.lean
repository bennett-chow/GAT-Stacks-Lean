/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedShrinkingSliceDetectsTheOriginalPole
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianFromPrescribedHeatBalls
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # Regularity of the original pole from two numerical tests on the selected closed rows -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.MetricFlowPair Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

attribute [local instance] ClosedLimitSolitonTrajectories.metric
  ClosedLimitSolitonTrajectories.measurable ClosedLimitSolitonTrajectories.borel

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


set_option maxHeartbeats 1800000 in
-- The prescribed slice instances reduce through the two nested metric-flow presentations.
set_option backward.isDefEq.respectTransparency false in
/-- Apply pinching and volume growth in balls retaining heat to the very presentation
whose entropy is the original pole entropy. No smooth comparison between two
separately chosen limiting manifolds is an input. -/
theorem regular_interior_pole_of_closed_heat_center_tests_at_time
    [CompactSpace N] [NeZero (Module.finrank ℝ E)] (dim : Module.finrank ℝ E = 4)
    (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    {b Y : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Z.limit.limit Z.limit.allTimes hb).Slice ⟨0, by simp⟩)
    (X : ClosedInteriorPresentedTangentWithClosedComparison
      (E := E) (N := N) Z.limit.limit Z.limit.allTimes hb z Y)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (tests : ∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n) (ε n) 1)
    (anchors : Tendsto X.presentation.unitNashAnchor atTop
      (𝓝 (⨆ r, ambientPointedNashBefore Z.limit.limit Z.limit.allTimes
        (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) r))) :
    ∀ (t : X.tangent.times), (t : ℝ) < 0 →
      ClosedHeatCenterRicciAndVolume (fun i => X.presentation.metric i (t : ℝ))
        (X.presentation.sliceKernel (t : ℝ)) →
        Z.limit.limit.flow.IsRegularPoint
          (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) := by
  intro t ht closedTests
  obtain ⟨⟨R⟩,everywhere,detect⟩ := Z.exists_detecting_shrinking_slice_at_negative_time
    dim radius trajectories hb z X vanish tests anchors t ht
  have conc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (X.bounds _ Subset.rfl).concentrated
  obtain ⟨Y,gaussian⟩ := X.presentation.gaussian_slice_of_closed_heat_center_tests dim radius
    X.all_times X.pole conc X.future_continuous t ht
    everywhere R closedTests
  exact detect Y gaussian

set_option maxHeartbeats 1800000 in
-- The prescribed slice instances reduce through the two nested metric-flow presentations.
set_option backward.isDefEq.respectTransparency false in
/-- Apply pinching and volume growth in balls retaining heat to the very presentation
whose entropy is the original pole entropy. No smooth comparison between two
separately chosen limiting manifolds is an input. -/
theorem regular_interior_pole_of_calibrated_closed_heat_center_tests
    [CompactSpace N] [NeZero (Module.finrank ℝ E)] (dim : Module.finrank ℝ E = 4)
    (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    {b Y : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Z.limit.limit Z.limit.allTimes hb).Slice ⟨0, by simp⟩)
    (X : ClosedInteriorPresentedTangentWithClosedComparison
      (E := E) (N := N) Z.limit.limit Z.limit.allTimes hb z Y)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (tests : ∀ n, X.presentation.rowAlmostSelfsimilar n 0 (X.presentation.pole n) (ε n) 1)
    (anchors : Tendsto X.presentation.unitNashAnchor atTop
      (𝓝 (⨆ r, ambientPointedNashBefore Z.limit.limit Z.limit.allTimes
        (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) r))) :
    letI := X.toClosedInteriorPresentedTangent.scale_nonzero
    ∀ S : SelectedInteriorTangentSlices Z.limit.limit Z.limit.allTimes hb z X.tangent X.scale,
      ClosedHeatCenterRicciAndVolume (fun i => X.presentation.metric i S.time)
        (X.presentation.sliceKernel S.time) →
        Z.limit.limit.flow.IsRegularPoint
          (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) := by
  let := X.toClosedInteriorPresentedTangent.scale_nonzero
  intro S closedTests
  exact Z.regular_interior_pole_of_closed_heat_center_tests_at_time dim radius trajectories hb z X
    vanish tests anchors ⟨S.time,S.mem_times none⟩ S.negative closedTests

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
