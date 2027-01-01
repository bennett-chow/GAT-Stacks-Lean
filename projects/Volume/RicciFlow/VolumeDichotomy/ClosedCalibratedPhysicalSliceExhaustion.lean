/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCalibratedTangentStages
import RicciFlow.VolumeDichotomy.ClosedConcentratedNativeSliceExhaustion
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyFromClosedRadii
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius
import RicciFlow.VolumeDichotomy.TangentGoodSourceSlices
import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Compact exhaustion on the physical source manifolds of the prescribed tangent -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

attribute [local instance] borelOf PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance {I : Set ℝ} (A : MetricFlowPair.{u} I) (s : A.times) :
    MeasurableSpace (A.flow.Slice s) := A.flow.measurableSpace s
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- A fixed change of metric scale preserves every spatial jet on the same maps.
The measures are the original specified measures on these embeddings. -/
def RegularSliceComparison.scaleMetrics {d : ℕ} {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D] [T2Space D]
    {g : SmoothRiemannianMetric (𝓡 d) D} {x : D} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {μ : ℕ → Measure N} {mass : Set D → ℝ} (A : RegularSliceComparison g x G μ mass)
    (a : ℝ) (ha : 0 < a) :
    RegularSliceComparison (scaleMetric a ha g) x (fun i => scaleMetric a ha (G i)) μ mass where
  domain := A.domain
  contains := A.contains
  seq := A.seq
  strict := A.strict
  embed := A.embed
  localDiffeo := A.localDiffeo
  injective := A.injective
  compactMass := A.compactMass
  metric := by
    have restrict : (scaleMetric a ha g).restrictOpen A.domain = scaleMetric a ha
        (g.restrictOpen A.domain) := by
      apply SmoothRiemannianMetric.ext_inner
      intro p v w
      rfl
    simpa only [localPullMetric_scaleMetric, restrict] using
      metricCInfConvOnCompacts_scale_all a ha _ _ _ A.metric

namespace ClosedNoncollapsedLimitPresentation
variable [NeZero (Module.finrank ℝ E)] {h b L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q}
  {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {budget W : ℝ} {ε : ℕ → ℝ} {poles : ℕ → N}

/-- At a fixed calibrated scale, start with any prescribed extraction of its closed rows.
One further extraction works before choosing the physical slice, its point or its compact.
The actual normalized source metric is exhausted by local diffeomorphisms into the
original closed manifold. The accompanying masses use the original terminal pole at h. -/
theorem OriginalCalibratedTangentStages.exhaust_physical_source_on_prescribed_rows
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (radius : BamlerCurvatureRadiusStatement E N)
    (k : ℕ) (row : ℕ → ℕ) (hrow : StrictMono row) :
    let c := (2 : ℝ≥0)^C.exponent k
    let G := closedLimitInteriorPast Q full hb
    let R := P.subsequence (C.row k ∘ row) ((C.strict k).comp hrow).tendsto_atTop
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ s : (G.rescaledPointedPair ⟨0, by simp⟩ z c).times,
      let t := interiorRescaledPhysicalTime Q full hb z c s
      let F := closedLimitStrictPast Q full
      ∀ (good : ∀ p : F.Slice t, F.HasLocalDimension ⟨t,p⟩ 4) (intr : F.IsIntrinsicAt t),
        let D := interiorScaledSourceRealization Q full hb z c s good intr
        let old := interiorOriginalSourceRealization Q full hb z c s good intr
        let law := (closedOriginalStrictPastPair Q full).conjugate.probability t
        ∀ (x : D.model.M) (K : Set D.model.M), IsCompact K →
          ∃ A : RegularSliceComparison D.model.metric x (fun i => (C.stage k).metric (row i) s)
            (R.sliceKernel t) (fun B => @Measure.real _
              ((closedOriginalStrictPastPair Q full).flow.measurableSpace t) law.val
              (old.identify '' B)),
            K ⊆ A.domain ∧ ∃ o, A.seq = fun i => σ (i+o) := by
  classical
  intro c G R
  let one := radius.toUnitSplitStatic
  let three := radius.toClosedPastThreeSplitUnitRegularity
  obtain ⟨σ,mono,atlas⟩ := R.original_native_compact_exhaustion_of_regular_chart_entropy dim
    full pole conc one three (closedRegularChartEntropyReference_of_closed_radii E N one three)
  let compare (S : MetricFlowPair (Iio h)) := ∀ t : S.times,
    ∀ (x : SliceManifold S.flow t 4) (K : Set (SliceManifold S.flow t 4)), IsCompact K →
      ∃ A : RegularSliceComparison (SliceManifold.metric S.flow t 4) x (fun i => R.metric i t)
        (R.sliceKernel t) (fun B => (S.conjugate.probability t).toMeasure.real
          (SliceManifold.toSlice t.2 '' B)),
        K ⊆ A.domain ∧ ∃ o, A.seq = fun i => σ (i+o)
  have base : compare (R.originalOpenPairs none) := by
    intro t
    have cover := atlas t
    dsimp only at cover
    rwa [dim] at cover
  have actual : compare (closedOriginalStrictPastPair Q full) :=
    (R.originalOpenPairs_limit_eq_prescribed full) ▸ base
  refine ⟨σ,mono,?_⟩
  intro s t F good intr D old law x K compact
  obtain ⟨A,inside,o,rows⟩ := actual t x K compact
  let a := (c : ℝ)^2
  let ha := sq_scale_pos (c := c)
  let scaled := A.scaleMetrics a ha
  have metrics : (fun i => (C.stage k).metric (row i) s) = fun i => scaleMetric a ha
      (R.metric i t) := by
    funext i
    rw [(C.physical k (row i)).2.1]
    change scaleMetric a ha (P.metric (C.row k (row i)) (b + (s : ℝ) / a)) =
      scaleMetric a ha (P.metric (C.row k (row i)) (t : ℝ))
    rw [show (t : ℝ) = b + (s : ℝ) / a from interiorRescaledPhysicalTime_coe Q full hb z c s]
  rw [metrics]
  exact ⟨scaled,inside,o,rows⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
