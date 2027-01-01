/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedGaussianFromRetainedPointedMetrics
import RicciFlow.VolumeDichotomy.FutureContinuousPoleRegularity
import RicciFlow.VolumeDichotomy.CarrilloNiFourDimensional

/-! # The pointed metric comparison needed to exclude a selected interior singularity -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness Bamler.SmoothFlow
open scoped Manifold Topology ContDiff ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace SelectedInteriorTangentSlices

/-- Pointed smooth comparison on the actual selected rows at a retained time.
The source basepoints converge in the same ambient correspondence used to
select the tangent. A further subsequence may be used for the smooth maps. -/
def HasRetainedPointedMetricComparison
    {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
    {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    {T : MetricFlowPair.{u} (Iic 0)} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
    (S : SelectedInteriorTangentSlices Q full hb z T scale)
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)
    (R : RiemannianSliceRealization (I := 𝓡 4) (T.flow.Slice ⟨S.time, S.mem_times none⟩)) : Prop :=
  ∃ (κ : ℕ → ℕ) (_ : StrictMono κ)
    (ht : ∀ o : Option ℕ, S.time ∈ S.correspondence.times (o.map κ))
    (point : ∀ n, (S.normalized hint (κ n)).model.M),
    Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
      ((S.normalized hint (κ n)).identify (point n))) atTop
        (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩ (R.identify R.model.basepoint))) ∧
    ∃ (θ : ℕ → ℕ) (_ : StrictMono θ)
      (maps : PointedRiemannianConvergenceMaps
        (⟨fun n => (S.normalized hint (κ n)).model.repoint (point n)⟩ :
          PointedRiemannianSeq (𝓡 4)) R.model θ)
      (metric : MetricConvergenceData maps),
      ∀ n, metric.domain n = CanonicalMetricCompactness.canonicalSourceData maps n

end SelectedInteriorTangentSlices

/-- The pointed metric comparisons used at one specified tangent, on the
retained times of the original convergence and at the shrinking slice supplied
by that tangent's geometry. -/
def ClosedLimitTangentGeometry.HasRetainedPointedMetricComparisons
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h}
    {b : ℝ} {hb : b < h} {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    (D : ClosedLimitTangentGeometry (E := E) (N := N) Q full hb z)
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t) : Prop :=
  letI := D.scale_nonzero
  ∀ (S : SelectedInteriorTangentSlices Q full hb z D.tangent D.scale)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (D.tangent.flow.Slice ⟨S.time, S.mem_times none⟩)),
    (∀ x : D.tangent.flow.Slice ⟨S.time, S.mem_times none⟩,
      D.tangent.flow.IsRegularPoint ⟨⟨S.time, S.mem_times none⟩,x⟩) →
    S.HasRetainedPointedMetricComparison hint R.toRiemannianSliceRealization

/-- At the interior pole, the tangent line and shrinking slice together with
retained pointed metrics imply regularity. The required actual source ball
masses are derived from retained convergence, including for the further rows
on which the metrics converge. -/
theorem closedLimit_interior_pole_regular_of_retained_pointed_metrics
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    (line : InteriorGaussianSplit (closedLimitStrictPast Q full))
    (conc : (closedLimitStrictPast Q full).IsHConcentrated (bamlerHn 4))
    (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)
    (good : ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : (closedLimitStrictPast Q full).Slice ⟨t,ht⟩,
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4)
    (ric : ∀ φ : (closedLimitStrictPast Q full).RegularChart, ∀ t ∈ φ.openTimes,
      ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x, 0 ≤ ricciTensor (φ.metric t) x v v)
    {b : ℝ} (hb : b < h) (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (D : ClosedLimitTangentGeometry (E := E) (N := N) Q full hb z)
    (reference : ∃ φ : (closedLimitStrictPast Q full).RegularChart,
      φ.dim = 4 ∧ b ∈ φ.openTimes ∧ Nonempty φ.Carrier)
    (metrics : D.HasRetainedPointedMetricComparisons hint) :
    Q.flow.IsRegularPoint (closedLimitInteriorPole Q full hb z) := by
  let : ∀ n, NeZero (D.scale n) := D.scale_nonzero
  obtain ⟨S⟩ := exists_selectedInteriorTangentSlices Q full hb z D.tangent D.all_times
    D.scale D.scale_tendsto D.isTangent good
  have reg := (line.atInteriorTime hb).tangent_metricRegular_all_negative_slices z D.tangent
    D.scale (interiorPastFlow_concentrated (closedLimitStrictPast Q full) conc hb)
    D.isTangent 4 D.spatial_covers D.soliton ⟨S.time, S.mem_times none⟩ S.negative
  obtain ⟨R⟩ := D.shrinking_slice ⟨S.time, S.mem_times none⟩ S.negative reg
  obtain ⟨κ,mono,ht,point,approach,θ,strict,maps,metric,canonical⟩ := metrics S R
    (fun x => D.regular_spacetime ⟨S.time, S.mem_times none⟩ S.negative x (reg x))
  obtain ⟨A⟩ := exists_interiorReferenceChart Q full hb reference
  apply D.gaussian_detects_regular ⟨S.time, S.mem_times none⟩ S.negative R
  exact S.shrinking_slice_isGaussian_of_retained_pointed_metrics hint D.scale_tendsto conc ric
    A R κ mono ht point approach θ strict maps metric canonical
    (carrilloNiFourDimensional R.model R.potential R.sigma)

end RicciFlow.VolumeDichotomy
