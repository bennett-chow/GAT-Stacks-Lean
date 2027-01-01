/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.ScalarNoncollapse
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar

/-!
# Scalar noncollapse under general smooth pointed limits

A scalar upper bound on an open limit ball leaves a positive inverse-radius
margin on each smaller ball. Uniform scalar convergence and actual ball capture
therefore transfer scalar noncollapse without assuming that the limit is flat.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open Integral.Measure Geometry.Curvature

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}


/-- Actual approximating balls about the image of any limit point are captured
inside images of slightly larger open limit balls. -/
theorem PointedRiemannianConvergenceMaps.eventually_ball_subset_image_ball_at
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (p : P.M) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᶠ i in atTop, riemannianBallOf P.metric p R ⊆ F.source i ∧
      riemannianBallOf (X.obj (phi i)).metric (F.map i p) r ⊆
        F.map i '' riemannianBallOf P.metric p R := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨L, hL, hLs⟩ := exists_between ((one_lt_div hr).mpr hrs)
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  have hc : RiemannianMetricComplete (I := I) P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  obtain ⟨N, hN⟩ := F.source_subset (hc.closedEBall_isCompact p R)
  filter_upwards [F.eventually_ball_subset_image_closed_ball C href hcomplete p
      hL ((lt_div_iff₀ hr).mp hLs), eventually_ge_atTop N] with i hi hNi
  refine ⟨fun x hx => hN i hNi (show riemannianEDistOf P.metric p x ≤
    ENNReal.ofReal R from hx.le), ?_⟩
  exact hi.2.trans (image_mono fun _ hx => hx.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hsR))

/-- Scalar noncollapse on every fixed scale eventually in the actual sequence
passes to every center and scale of a complete smooth limit, with the same constant.
Neither global scalar flatness nor noncollapse of the limit is assumed. -/
theorem PointedRiemannianConvergenceMaps.scalar_noncollapse_of_eventually_scalar_noncollapse
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (κ : ℝ)
    (hnoncollapse : ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, ∀ q : (X.obj (phi i)).M,
      (∀ y ∈ riemannianBallOf (X.obj (phi i)).metric q r,
        metricScalarAt (X.obj (phi i)).metric y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric
          (riemannianBallOf (X.obj (phi i)).metric q r))
    (p : P.M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x ∈ riemannianBallOf P.metric p R, metricScalarAt P.metric x ≤ (R ^ 2)⁻¹) :
    ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric p R) := by
  have hsmall (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric p R) := by
    obtain ⟨b, hrb, hbR⟩ := exists_between hrR
    have hc : RiemannianMetricComplete (I := I) P.metric :=
      ⟨MetricComplete.complete P hcomplete⟩
    let K := riemannianClosedBallOf P.metric p b
    have hK : IsCompact K := hc.closedEBall_isCompact p b
    have hconv := C.converges K hK 2
    rw [show C.domain = CanonicalMetricCompactness.canonicalSourceData F from
      funext hcanonical] at hconv
    have hsconv := pointedScalar_tendstoUniformlyOn_of_canonical_metric_convergence hK hconv
    have hε : 0 < (r ^ 2)⁻¹ - (R ^ 2)⁻¹ := by
      apply sub_pos.mpr
      apply (inv_lt_inv₀ (sq_pos_of_pos hR) (sq_pos_of_pos hr)).mpr
      exact (sq_lt_sq₀ hr.le hR.le).mpr hrR
    have hs := Metric.tendstoUniformlyOn_iff.mp hsconv _ hε
    apply ge_of_tendsto (F.tendsto_volume_image_ball C hcanonical hcomplete p R)
    filter_upwards [F.eventually_ball_subset_image_ball_at C hcanonical hcomplete p hr hrb,
      hnoncollapse r hr, hs] with i hball hi hsi
    have hv : ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric
          (riemannianBallOf (X.obj (phi i)).metric (F.map i p) r) := by
      apply hi (F.map i p)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hball.2 hy
      have hxK : x ∈ K := (show riemannianEDistOf P.metric p x ≤ ENNReal.ofReal b from hx.le)
      have hxR : x ∈ riemannianBallOf P.metric p R := hx.trans_le
        (ENNReal.ofReal_le_ofReal hbR.le)
      have hh := hsi x hxK
      rw [Real.dist_eq] at hh
      have hpos := (abs_lt.mp hh).1
      have hneg := (abs_lt.mp hh).2
      have hb := hscalar x hxR
      linarith
    apply hv.trans (measure_mono ?_)
    exact hball.2.trans (image_mono fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hbR.le))
  let : NeBot (𝓝[Ioo 0 R] R) := right_nhdsWithin_Ioo_neBot hR
  have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (κ * r ^ Module.finrank ℝ E)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow _))
  apply le_of_tendsto (x := 𝓝[Ioo 0 R] R)
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hsmall r hr.1 hr.2
end DifferentialGeometry.CheegerGromovCompactness
