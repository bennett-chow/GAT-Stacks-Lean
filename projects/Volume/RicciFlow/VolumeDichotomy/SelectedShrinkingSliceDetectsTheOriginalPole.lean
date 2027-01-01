/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.VolumeDichotomy.SelectedPresentation
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # Gaussian detection at the original interior pole on its selected shrinking slice -/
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
/-- The shrinking realization is obtained before choosing any smooth or measure
comparison with the original source. Gaussianity on this realization detects the
original interior pole, on the entropy-calibrated presentation itself. -/
theorem exists_detecting_shrinking_slice_at_negative_time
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
      Nonempty (ShrinkerSliceRealization
          (I := 𝓡 4) (X.tangent.flow.Slice t)) ∧
        (∀ x : X.tangent.flow.Slice t,
          X.tangent.flow.IsRegularPoint ⟨t,x⟩) ∧
        ∀ R : ShrinkerSliceRealization (I := 𝓡 4)
            (X.tangent.flow.Slice t),
          isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
          R.model.metric R.potential R.sigma →
            Z.limit.limit.flow.IsRegularPoint
              (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) := by
  let := X.toClosedInteriorPresentedTangent.scale_nonzero
  intro t ht
  have conc : Z.limit.limit.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (Z.limit.bounds _ Subset.rfl).concentrated
  have tc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (X.bounds _ Subset.rfl).concentrated
  obtain ⟨A,reg⟩ := trajectories dim X.presentation X.all_times X.pole X.future_continuous tc
    X.closedComparison_complete X.closedComparison_separable ε _ vanish tests anchors
  have physical (t : X.tangent.times) (ht : (t : ℝ) < 0) (y : X.tangent.flow.Slice t)
      (hy : IsMetricRegularPoint 4 y) : X.tangent.flow.IsRegularPoint ⟨t,y⟩ := by
    let a : ↥(X.tangent.times ∩ Iio (0 : ℝ)) := ⟨t,t.2,ht⟩
    let : NeZero (solitonScale a) := ⟨(solitonScale_pos ht).ne'⟩
    let e := (A.action.slice a).toDilationEquiv |>.trans
      (ScaledMetric.dilationEquiv (solitonScale a) A.space).symm
    have model : IsMetricRegularPoint 4 (A.action.phi a y) :=
      (metricRegularPoint_dilation_iff 4 e y).mpr hy
    exact (congrArg (fun v : X.tangent.flow.Slice t => X.tangent.flow.IsRegularPoint ⟨t,v⟩)
      (A.action.phiInv_phi a y)).mp (reg t ht _ model)
  have soliton : IsMetricSoliton (tangentNegativeFlow X.tangent)
      (tangentNegativeConjugate X.tangent) := ⟨A.times,A.space,_,_,_,⟨A.action⟩⟩
  have covers := X.presentation.tangent_spatial_covers_of_dense_trajectory_drift dim X.all_times
    X.pole tc radius.toUnitSplitStatic radius.toClosedPastThreeSplitUnitRegularity
    A.action A.center A.trajectorySet A.dense A.drift
  have regSlice := (Z.split.atInteriorTime hb).tangent_metricRegular_all_negative_slices
    z X.tangent X.scale (interiorPastFlow_concentrated Z.limit.strictPast
      (IsHConcentrated.restrict Z.limit.limit.flow conc _) hb)
    X.isTangent 4 covers soliton t ht
  have everywhere := fun x => physical t ht x (regSlice x)
  have shrink := X.presentation.tangent_shrinking_slice_of_spacetime_regular dim X.all_times
    X.pole tc radius.toUnitSplitStatic radius.toClosedPastThreeSplitUnitRegularity
    vanish (.of_forall tests) X.future_continuous _ ht everywhere
  exact ⟨shrink, everywhere, Z.presentation.original_regular_of_selected_gaussian_tangent
    dim Z.limit.allTimes Z.limit.pole conc radius.toUnitSplitStatic
    radius.toClosedPastThreeSplitUnitRegularity X.toClosedInteriorPresentedTangent
    soliton anchors vanish (.of_forall tests) physical _ ht⟩

set_option maxHeartbeats 1800000 in
-- The prescribed slice instances reduce through the two nested metric-flow presentations.
set_option backward.isDefEq.respectTransparency false in
/-- The shrinking realization is obtained before choosing any smooth or measure
comparison with the original source. Gaussianity on this realization detects the
original interior pole, on the entropy-calibrated presentation itself. -/
theorem exists_shrinking_slice_detecting_the_original_calibrated_pole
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
      Nonempty (ShrinkerSliceRealization
          (I := 𝓡 4) (X.tangent.flow.Slice ⟨S.time,S.mem_times none⟩)) ∧
        (∀ x : X.tangent.flow.Slice ⟨S.time,S.mem_times none⟩,
          X.tangent.flow.IsRegularPoint ⟨⟨S.time,S.mem_times none⟩,x⟩) ∧
        ∀ R : ShrinkerSliceRealization (I := 𝓡 4)
            (X.tangent.flow.Slice ⟨S.time,S.mem_times none⟩),
          isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
          R.model.metric R.potential R.sigma →
            Z.limit.limit.flow.IsRegularPoint
              (closedLimitInteriorPole Z.limit.limit Z.limit.allTimes hb z) := by
  let := X.toClosedInteriorPresentedTangent.scale_nonzero
  intro S
  exact Z.exists_detecting_shrinking_slice_at_negative_time dim radius trajectories hb z X
    vanish tests anchors ⟨S.time,S.mem_times none⟩ S.negative

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
