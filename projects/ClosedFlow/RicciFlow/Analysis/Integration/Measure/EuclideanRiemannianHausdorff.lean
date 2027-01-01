/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianHausdorff
import RicciFlow.Analysis.Integration.Measure.HausdorffScaling
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean

/-! # Actual Euclidean Riemannian area equals normalized Hausdorff area -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry Manifold Bundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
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

/-- The actual Euclidean metric gives exactly standard Euclidean normalized
Hausdorff measure on every set, in every degree, retaining infinite values. -/
theorem riemannianHausdorffMeasure_euclideanMetric_apply {n : ℕ} (d : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    riemannianHausdorffMeasure (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) d S =
      Measure.euclideanHausdorffMeasure d S := by
  let X := EuclideanSpace ℝ (Fin n)
  have hh := @euclideanHausdorffMeasure_image_of_edist_mul X X
    inferInstance (metricEMetric (euclideanMetric (E := X)))
    (WithLp.measurableSpace 2 ((i : Fin n) → ℝ)) inferInstance
    (borel X) (@BorelSpace.mk X _ (borel X) rfl) id 1 zero_lt_one (by
      intro x y
      rw [metricEMetric_edist]
      change riemannianEDistOf (standardEuclideanMetric X) x y = (1 : ℝ≥0∞) * edist x y
      rw [riemannianEDistOf_standardEuclideanMetric, one_mul]) d S
  simpa only [image_id, ENNReal.coe_one, one_pow, one_mul,
    riemannianHausdorffMeasure, metricEMetric] using hh

/-- The frontier-area definition has the expected Euclidean normalization. -/
theorem boundaryArea_euclideanMetric {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    boundaryArea (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S =
      Measure.euclideanHausdorffMeasure (n - 1) (frontier S) := by
  simpa only [boundaryArea, finrank_euclideanSpace_fin] using
    riemannianHausdorffMeasure_euclideanMetric_apply (n - 1) (frontier S)

end RicciFlow.Analysis.Integration.Measure
