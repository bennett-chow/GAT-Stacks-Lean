/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedGaussianFromPrescribedSourceVolume
import RicciFlow.VolumeDichotomy.SelectedShrinkingSliceDetectsTheOriginalPole
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # The regularity consumer on the actual entropy-calibrated tangent and its retained rows -/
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

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


set_option maxHeartbeats 1800000 in
-- The prescribed slice instances reduce through the two nested metric-flow presentations.
set_option backward.isDefEq.respectTransparency false in
/-- Take the tangent, the retained time and its source representatives before constructing
any smooth comparison. On this very tangent one obtains a complete shrinking realization.
Pointed comparison at its basepoint on the supplied rows proves regularity of the
original interior pole. -/
theorem regular_interior_pole_of_calibrated_tangent_source_metrics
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
      (∀ p : X.tangent.flow.Slice ⟨S.time, S.mem_times none⟩,
        Nonempty (S.SourceCentersWithVolume Z.intrinsic p)) →
      ∃ (R : ShrinkerSliceRealization (I := 𝓡 4)
        (X.tangent.flow.Slice ⟨S.time, S.mem_times none⟩))
        (P : S.SourceCentersWithVolume Z.intrinsic (R.identify R.model.basepoint)),
        (∀ x : X.tangent.flow.Slice ⟨S.time, S.mem_times none⟩,
          X.tangent.flow.IsRegularPoint ⟨⟨S.time,S.mem_times none⟩,x⟩) ∧
        ∀ (θ : ℕ → ℕ) (_ : StrictMono θ)
          (maps : PointedRiemannianConvergenceMaps
            (⟨fun n => (S.normalized Z.intrinsic (P.rows n)).model.repoint (P.point n)⟩ :
              PointedRiemannianSeq (𝓡 4)) R.model θ) (metric : MetricConvergenceData maps),
          (∀ n, metric.domain n = CanonicalMetricCompactness.canonicalSourceData maps n) →
          Z.limit.limit.flow.IsRegularPoint
            (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) := by
  let := X.toClosedInteriorPresentedTangent.scale_nonzero
  intro S centers
  obtain ⟨⟨R⟩,reg,detect⟩ := Z.exists_shrinking_slice_detecting_the_original_calibrated_pole
    dim radius trajectories hb z X vanish tests anchors S
  obtain ⟨P⟩ := centers (R.identify R.model.basepoint)
  refine ⟨R,P,reg,?_⟩
  intro θ strict maps metric canonical
  apply detect R
  exact S.shrinking_slice_isGaussian_of_prescribed_source_volume Z.intrinsic X.scale_tendsto
    (fun φ t ht x v => ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ _
      (Z.cone φ t ht x) v) R P strict maps metric canonical

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
