/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage

/-! # Scalar bounds on balls of the approximating pointed manifolds

In a smooth pointed limit with complete limit metric, each fixed-radius ball on the
approximating side has uniformly bounded scalar curvature, including points chosen
independently of the convergence embeddings.
-/

open Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness
universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, v, w} I} {P : PointedRiemannianManifold.{u, v, w} I}
  {φ : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Uniform scalar bound on the full approximating ball of any fixed radius. -/
theorem MetricConvergenceData.eventually_scalar_bound_on_ball
    {F : PointedRiemannianConvergenceMaps X P φ} (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hc : MetricComplete P) (r : ℝ) :
    ∃ B > 0, ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (X.obj (φ i)).metric
      (X.obj (φ i)).basepoint r, |metricScalarAt (X.obj (φ i)).metric y| ≤ B := by
  let R := 2 * r + 1
  let K := riemannianClosedBallOf P.metric P.basepoint R
  let _ : TopologicalSpace.MetrizableSpace P.M := _root_.Manifold.metrizableSpace I P.M
  have hcomplete : RiemannianMetricComplete (I := I) P.metric := ⟨hc.complete⟩
  have hK : IsCompact K := hcomplete.closedEBall_isCompact _ _
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  have hball := F.eventually_ball_subset_image_closed_ball C href hc P.basepoint
    (A := r) (R := R) (L := 2) (by norm_num) (by dsimp [R]; linarith)
  obtain ⟨B, hB, hb⟩ := exists_pointed_scalar_bound_on_compact C hcanonical K hK
  refine ⟨B, hB, ?_⟩
  filter_upwards [hball, hb] with i hcap hi
  intro y hy
  rw [show F.map i P.basepoint = _ from F.basepoint_map i] at hcap
  obtain ⟨z, hz, rfl⟩ := hcap.2 hy
  exact hi.2 z hz

/-- Points where scalar curvature diverges leave every fixed intrinsic ball whenever
the sequence converges smoothly to a complete limit. -/
theorem MetricConvergenceData.edist_tendsto_top_of_scalar
    {F : PointedRiemannianConvergenceMaps X P φ} (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hc : MetricComplete P) (y : ∀ i, (X.obj (φ i)).M)
    (hy : Tendsto (fun i => |metricScalarAt (X.obj (φ i)).metric (y i)|) atTop atTop) :
    Tendsto (fun i => riemannianEDistOf (X.obj (φ i)).metric (X.obj (φ i)).basepoint (y i))
      atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
  intro r
  obtain ⟨B, _, hb⟩ := C.eventually_scalar_bound_on_ball hcanonical hc ((r : ℝ) + 1)
  filter_upwards [hb, hy.eventually (eventually_gt_atTop B)] with i hi hyi
  by_contra! h
  apply hyi.not_ge (hi (y i) ?_)
  change _ < ENNReal.ofReal ((r : ℝ) + 1)
  exact lt_of_le_of_lt h (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg |>.mpr (by linarith))

end DifferentialGeometry.CheegerGromovCompactness
