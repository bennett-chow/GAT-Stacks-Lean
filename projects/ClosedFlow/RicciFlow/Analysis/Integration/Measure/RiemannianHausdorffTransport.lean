/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianVolumeHausdorff
import RicciFlow.Analysis.Integration.Measure.HausdorffScaling
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import RicciFlow.Analysis.Integration.Measure.HausdorffEmbedding
import RicciFlow.Geometry.Metric.Immersion.LocalDistance
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

/-! # Hausdorff comparison and transport in every dimension -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Integration.Measure
section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private abbrev metricEMetric (g : SmoothRiemannianMetric I M) : EMetricSpace M :=
  letI : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : T3Space M := inferInstance
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric I M

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricEMetric_edist (g : SmoothRiemannianMetric I M) (x y : M) :
    @edist M (metricEMetric g).toPseudoEMetricSpace.toEDist x y =
      riemannianEDistOf g x y := by
  let : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  change Manifold.riemannianEDist I x y = riemannianEDistOf g x y
  exact (riemannianEDistOf_eq_riemannianEDist g
    (DifferentialGeometry.Geometry.Riemannian.isMetricNorm_of_riemannianBundle g) x y).symm

/-- A quadratic metric upper bound gives the exact Hausdorff distortion
power in every dimension. Infinite measures and arbitrary sets are retained. -/
theorem riemannianHausdorffMeasure_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {L : ℝ} (hL : 0 < L)
    (hmetric : ∀ x v, h.inner x v v ≤ L ^ 2 * g.inner x v v)
    (d : ℕ) (S : Set M) :
    riemannianHausdorffMeasure h d S ≤
      ENNReal.ofReal L ^ d * riemannianHausdorffMeasure g d S := by
  let K : ℝ≥0 := ⟨L, hL.le⟩
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal L := ENNReal.coe_nnreal_eq _
  have hLip : @LipschitzOnWith M M (metricEMetric g).toPseudoEMetricSpace
      (metricEMetric h).toPseudoEMetricSpace K id S := by
    intro x _ y _
    rw [metricEMetric_edist, metricEMetric_edist, hK]
    simpa only [id_eq, Real.sqrt_sq hL.le] using
      edistOf_le_of_quad g h (sq_pos_of_pos hL) hmetric x y
  have hh := @euclideanHausdorffMeasure_image_le_of_lipschitzOn M M
    (metricEMetric g) (metricEMetric h) (borel M) ⟨rfl⟩ (borel M) ⟨rfl⟩ id K S hLip d
  simpa only [image_id, hK, riemannianHausdorffMeasure, metricEMetric] using hh

/-- Boundary area has exponent n-1 under the same actual metric comparison. -/
theorem boundaryArea_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {L : ℝ} (hL : 0 < L)
    (hmetric : ∀ x v, h.inner x v v ≤ L ^ 2 * g.inner x v v) (Ω : Set M) :
    boundaryArea h Ω ≤ ENNReal.ofReal L ^ (Module.finrank ℝ E - 1) * boundaryArea g Ω :=
  riemannianHausdorffMeasure_le_of_inner_le g h hL hmetric _ _

end Metric

variable {m n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) H} [I.Boundaryless]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A smooth isometric embedding preserves normalized Hausdorff measure
in every dimension, even when ambient distances shorten outside its image. -/
theorem map_riemannianHausdorffMeasure_eq_restrict_of_isometric_embedding
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hemb : Topology.IsEmbedding f)
    (hmetric : ∀ p v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w) (d : ℕ) :
    (riemannianHausdorffMeasure g d).map f =
      (riemannianHausdorffMeasure h d).restrict (range f) := by
  let : EMetricSpace M := metricEMetric g
  let : EMetricSpace N := metricEMetric h
  have hr : MeasurableSet (range f) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hmeas : MeasurableEmbedding f := hemb.measurableEmbedding hr
  have hlocal : ∀ K : ℝ≥0, 1 < K → ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U,
        edist (f x) (f y) ≤ (K : ℝ≥0∞) ^ 3 * edist x y ∧
        edist x y ≤ (K : ℝ≥0∞) ^ 3 * edist (f x) (f y) := by
    intro K hK p
    obtain ⟨U, hU, hp, hdist⟩ :=
      RicciFlow.Geometry.Metric.Immersion.exists_open_riemannianEDist_comparison
        g h (hf p) (hmetric p) K hK
    refine ⟨U, hU, hp, ?_⟩
    intro x hx y hy
    simpa only [metricEMetric_edist] using hdist x hx y hy
  have heq := map_euclideanHausdorffMeasure_eq_restrict_of_locally_almost_isometry
    hmeas 3 d hlocal
  exact heq

/-- Every subset has the same intrinsic and ambient normalized Hausdorff
measure under a smooth isometric embedding, with no finiteness assumption. -/
theorem image_riemannianHausdorffMeasure_eq_of_isometric_embedding
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hemb : Topology.IsEmbedding f)
    (hmetric : ∀ p v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w) (d : ℕ) (S : Set M) :
    riemannianHausdorffMeasure g d S =
      riemannianHausdorffMeasure h d (f '' S) := by
  have hr : MeasurableSet (range f) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hm := hemb.measurableEmbedding hr
  have he := congrArg (fun μ : Measure N => μ (f '' S))
    (map_riemannianHausdorffMeasure_eq_restrict_of_isometric_embedding g h hf hemb hmetric d)
  rw [hm.map_apply, preimage_image_eq _ hemb.injective,
    Measure.restrict_apply' hr, inter_eq_left.mpr (image_subset_range _ _)] at he
  exact he

end RicciFlow.Analysis.Integration.Measure
