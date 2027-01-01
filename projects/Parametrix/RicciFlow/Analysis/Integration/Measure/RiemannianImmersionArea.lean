/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianVolumeHausdorff
import RicciFlow.Analysis.Integration.Measure.HausdorffEmbedding
import RicciFlow.Geometry.Metric.Immersion.LocalDistance
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

/-! # Exact ambient area of a smooth isometric embedding -/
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

/-- The volume of an actually isometrically embedded smooth manifold is the
ambient normalized Hausdorff measure on its image. Intrinsic and ambient distances
need not agree globally; their local distortion is produced from the differential. -/
theorem map_riemannianVolumeMeasure_eq_hausdorff_restrict
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hemb : Topology.IsEmbedding f)
    (hmetric : ∀ p v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w) :
    (riemannianVolumeMeasure (I := I) (M := M) g).map f =
      (riemannianHausdorffMeasure h m).restrict (range f) := by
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
    hmeas 3 m hlocal
  rw [riemannianVolumeMeasure_eq_riemannianHausdorffMeasure g]
  exact heq

/-- The same actual embedding as a measure-preserving map into its ambient
Hausdorff measure restricted to the image, ready for integral transport. -/
theorem measurePreserving_isometric_embedding
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hemb : Topology.IsEmbedding f)
    (hmetric : ∀ p v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w) :
    MeasurePreserving f (riemannianVolumeMeasure (I := I) (M := M) g)
      ((riemannianHausdorffMeasure h m).restrict (range f)) :=
  ⟨hf.continuous.measurable,
    map_riemannianVolumeMeasure_eq_hausdorff_restrict g h hf hemb hmetric⟩

/-- For the actual pullback metric of a smooth embedding, the isometry law is
proved by its definition. This supplies the induced-area comparison without
asking the caller to provide a free metric witness. -/
theorem measurePreserving_pullback_embedding
    (h : SmoothRiemannianMetric J N) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hemb : Topology.IsEmbedding f)
    (himm : ∀ p, Function.Injective (mfderiv I J f p)) :
    MeasurePreserving f
      (riemannianVolumeMeasure (I := I) (M := M) (h.pullback f hf himm))
      ((riemannianHausdorffMeasure h m).restrict (range f)) := by
  apply measurePreserving_isometric_embedding _ h hf hemb
  intro p v w
  rfl

/-- Every subset of an isometrically embedded manifold has exactly its intrinsic
volume as ambient normalized Hausdorff area, including nonmeasurable subsets
under the measures' outer-measure interpretation. -/
theorem image_riemannianVolumeMeasure_eq_hausdorff
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hemb : Topology.IsEmbedding f)
    (hmetric : ∀ p v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w) (S : Set M) :
    riemannianVolumeMeasure (I := I) (M := M) g S =
      riemannianHausdorffMeasure h m (f '' S) := by
  have hr : MeasurableSet (range f) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hm := hemb.measurableEmbedding hr
  have he := congrArg (fun μ : Measure N => μ (f '' S))
    (map_riemannianVolumeMeasure_eq_hausdorff_restrict g h hf hemb hmetric)
  rw [hm.map_apply, preimage_image_eq _ hemb.injective,
    Measure.restrict_apply' hr, inter_eq_left.mpr (image_subset_range _ _)] at he
  exact he

end RicciFlow.Analysis.Integration.Measure
