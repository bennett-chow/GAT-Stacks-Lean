/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.Balls
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-!
# Scalar-flat limits from rescaled scalar bounds

The scalar curvature is the actual contraction of metric curvature. The bound
is imposed on the original metrics at the prescribed image points; its ratio to
the metric scale tends to zero. Smooth convergence and the scalar scaling law
then force scalar-flatness of the limit. CFSZ arXiv v2, Proposition 7, p. 6,
uses a uniform bound before rescaling; Proposition 8 needs bounds on fixed
rescaled balls. This statement permits either source of the numerical bound.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Curvature
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- Bounds on the original scalar curvatures that are negligible compared
with the metric rescaling factors force the canonical smooth limit to be scalar flat. -/
theorem PointedRiemannianConvergenceMaps.scalar_eq_zero_of_rescaled_bound
    (Q : PointedRiemannianSeq.{u, uE, uH} I) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (Q.obj i).scaleMetric (c i) (hc i)⟩ P phi)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (b : ℕ → ℝ) (hsmall : Tendsto (fun i => b (phi i) / c (phi i)) atTop (𝓝 0))
    (hbound : ∀ x : P.M, ∀ᶠ i in atTop,
      |metricScalarAt (Q.obj (phi i)).metric (F.map i x)| ≤ b (phi i)) :
    ∀ x : P.M, metricScalarAt P.metric x = 0 := by
  intro x
  have hconv (K : Set P.M) (hK : IsCompact K) :
      metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F) K 2 := by
    have hh := C.converges K hK 2
    rwa [show C.domain = CanonicalMetricCompactness.canonicalSourceData F from
      funext hcanonical] at hh
  have ht := pointedScalar_tendsto_of_tendsto_of_canonical_metric_convergence hconv
    (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds)
  have hz : Tendsto (fun i =>
      |metricScalarAt ((Q.obj (phi i)).scaleMetric (c (phi i)) (hc (phi i))).metric
        (F.map i x)|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hsmall
    filter_upwards [hbound x] with i hi
    change |metricScalarAt (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i))
      (Q.obj (phi i)).metric) (F.map i x)| ≤ _
    erw [metricScalarAt_scaleMetric]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hc (phi i)))]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (hc (phi i)).le)
  exact abs_eq_zero.mp (tendsto_nhds_unique ht.abs hz)

variable [NeZero (Module.finrank ℝ E)] {X : PointedRiemannianSeq.{u, uE, uH} I}

/-- Scalar curvature tending uniformly to zero on every fixed approximating
ball forces a complete connected canonical pointed smooth limit to be scalar flat.
The smallness hypothesis concerns actual metric balls, not image sets chosen by
an unspecified convergence map. -/
theorem PointedRiemannianConvergenceMaps.scalar_eq_zero_of_small_on_balls
    [PreconnectedSpace P.M]
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P)
    (hsmall : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ y ∈ riemannianClosedBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint R,
        |metricScalarAt (X.obj (phi i)).metric y| < ε) :
    ∀ x : P.M, metricScalarAt P.metric x = 0 := by
  intro x
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  obtain ⟨R, hR, hmap⟩ := F.exists_eventually_image_compact_subset_ball C href hcomplete
    (isCompact_singleton (x := x))
  have hconv (K : Set P.M) (hK : IsCompact K) :
      metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F) K 2 := by
    have hh := C.converges K hK 2
    rwa [show C.domain = CanonicalMetricCompactness.canonicalSourceData F from
      funext hcanonical] at hh
  have ht := pointedScalar_tendsto_of_tendsto_of_canonical_metric_convergence hconv
    (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds)
  have hz : Tendsto (fun i => metricScalarAt (X.obj (phi i)).metric (F.map i x))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall R hR ε hε, hmap] with i hi hmi
    simpa only [Real.dist_eq, sub_zero] using
      hi (F.map i x) (hmi.2 (mem_image_of_mem _ (mem_singleton x)))
  exact tendsto_nhds_unique ht hz

end DifferentialGeometry.CheegerGromovCompactness
