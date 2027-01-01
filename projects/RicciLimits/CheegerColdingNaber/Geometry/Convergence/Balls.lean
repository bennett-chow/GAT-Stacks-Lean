/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.Volume

/-!
# Balls under canonical pointed smooth convergence

A smaller approximating ball lies inside the image of a larger limit ball.
The image volumes of fixed limit balls converge, including balls with no
assumed boundary regularity. Only the limit metric needs to be complete.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open Integral.Measure

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private local instance (Q : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace Q.M := borel Q.M
private local instance (Q : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace Q.M := ⟨rfl⟩

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- Eventual containment uses actual pulled-back metric convergence. It does not
require completeness of the approximating metrics. -/
theorem PointedRiemannianConvergenceMaps.eventually_ball_subset_image_ball
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᶠ i in atTop, riemannianBallOf P.metric P.basepoint R ⊆ F.source i ∧
      riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint r ⊆
        F.map i '' riemannianBallOf P.metric P.basepoint R := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨L, hL, hLs⟩ := exists_between ((one_lt_div hr).mpr hrs)
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  have hc : RiemannianMetricComplete (I := I) P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  obtain ⟨N, hN⟩ := F.source_subset (hc.closedEBall_isCompact P.basepoint R)
  filter_upwards [F.eventually_ball_subset_image_closed_ball C href hcomplete P.basepoint
      hL ((lt_div_iff₀ hr).mp hLs), eventually_ge_atTop N] with i hi hNi
  refine ⟨fun x hx => hN i hNi (show riemannianEDistOf P.metric P.basepoint x ≤
    ENNReal.ofReal R from hx.le), ?_⟩
  rw [← F.basepoint_map i]
  exact hi.2.trans (image_mono fun _ hx => hx.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hsR))

/-- The images of a fixed open limit ball have volumes converging to its volume.
No zero-measure sphere assertion is needed. -/
theorem PointedRiemannianConvergenceMaps.tendsto_volume_image_ball
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (p : P.M) (R : ℝ) :
    Tendsto (fun i => riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M)
      (X.obj (phi i)).metric (F.map i '' riemannianBallOf P.metric p R)) atTop
      (𝓝 (riemannianVolumeMeasure (I := I) (M := P.M) P.metric
        (riemannianBallOf P.metric p R))) := by
  have hc : RiemannianMetricComplete (I := I) P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  apply F.tendsto_volume_image_of_subset_compact C hcanonical (hc.closedEBall_isCompact p R)
  · exact (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist P.metric p)
      continuous_const).measurableSet
  · exact fun x hx => (show riemannianEDistOf P.metric p x ≤ ENNReal.ofReal R from hx.le)

/-- Eventual lower volume bounds for every fixed approximating radius pass to
the limit with the same constant and exponent. The statement does not assume a
volume bound or volume-convergence axiom for the limit. -/
theorem PointedRiemannianConvergenceMaps.volume_ball_lower_bound
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (κ : ℝ) (n : ℕ)
    (hlower : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      ENNReal.ofReal (κ * r ^ n) ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M)
          (X.obj (phi i)).metric
          (riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint r))
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (κ * R ^ n) ≤
      riemannianVolumeMeasure (I := I) (M := P.M) P.metric
        (riemannianBallOf P.metric P.basepoint R) := by
  have hsmall (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ENNReal.ofReal (κ * r ^ n) ≤
        riemannianVolumeMeasure (I := I) (M := P.M) P.metric
          (riemannianBallOf P.metric P.basepoint R) := by
    apply ge_of_tendsto (F.tendsto_volume_image_ball C hcanonical hcomplete P.basepoint R)
    filter_upwards [hlower r hr,
      F.eventually_ball_subset_image_ball C hcanonical hcomplete hr hrR] with i hi hball
    exact hi.trans (measure_mono hball.2)
  let : NeBot (𝓝[Ioo 0 R] R) := right_nhdsWithin_Ioo_neBot hR
  have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (κ * r ^ n)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow n))
  apply le_of_tendsto (x := 𝓝[Ioo 0 R] R)
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hsmall r hr.1 hr.2

/-- Canonical convergence to a complete limit captures every fixed source closed
ball in the target of the prescribed convergence map, eventually. -/
theorem PointedRiemannianConvergenceMaps.eventually_closedBall_subset_target
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, riemannianClosedBallOf (X.obj (phi i)).metric
      (X.obj (phi i)).basepoint R ⊆ F.target i := by
  have hh := F.eventually_ball_subset_image_ball C hcanonical hcomplete
    (r := R + 1) (R := R + 2) (by linarith) (by linarith)
  filter_upwards [hh] with i hi
  intro z hz
  have hb : z ∈ riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint
      (R + 1) := hz.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨x, hx, rfl⟩ := hi.2 hb
  exact (F.partialDiffeomorph i).map_source' (hi.1 hx)
end DifferentialGeometry.CheegerGromovCompactness
