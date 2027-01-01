/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
import RicciFlow.VolumeDichotomy.KernelTangentVolume

/-! Transfer actual smooth source-ball lower bounds to a complete pointed
smooth limit. Native first-exit ball capture and compact-image volume
convergence replace an assumed ball-volume convergence statement. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) : BorelSpace P.M := ⟨rfl⟩

/-- A fixed-radius source-ball volume bound passes to an actual closed ball of
the complete limit through the native smooth convergence embeddings. -/
theorem pointed_limit_closed_ball_volume_lower
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {φ : ℕ → ℕ} (Φ : PointedRiemannianConvergenceMaps X P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hcomplete : MetricComplete P) {κ A : ℝ} (hA : 0 < A)
    (hsource : ∀ᶠ i in atTop,
      ENNReal.ofReal (κ * A ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
          (riemannianBallOf (X.obj (φ i)).metric (X.obj (φ i)).basepoint A)) :
    ENNReal.ofReal (κ * A ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I P.M P.metric
        (riemannianClosedBallOf P.metric P.basepoint (2*A)) := by
  let K := riemannianClosedBallOf P.metric P.basepoint (2*A)
  have hc : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hcomplete⟩
  have hK : IsCompact K := hc.closedEBall_isCompact P.basepoint (2*A)
  have href (i : ℕ) : (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    rw [hcanonical i]
    rfl
  have hcapture := Φ.eventually_ball_subset_image_closed_ball C href hcomplete P.basepoint
    (A := A) (R := 2*A) (L := 3/2) (by norm_num) (by nlinarith)
  have hvol := Φ.tendsto_setLIntegral_image C hcanonical hK
    (fun _ _ => (1 : ℝ≥0∞)) (fun _ => measurable_const) (f := fun _ => 1)
    (B := 1) (by norm_num) (Eventually.of_forall (fun _ _ _ => le_rfl))
    (fun _ _ => tendsto_const_nhds)
  simp only [lintegral_one, Measure.restrict_apply_univ] at hvol
  apply ge_of_tendsto hvol
  filter_upwards [hsource,hcapture] with i hs hi
  have hb := hi.2
  change riemannianBallOf (X.obj (φ i)).metric
    (Φ.partialDiffeomorph i P.basepoint) A ⊆ Φ.map i '' K at hb
  rw [Φ.basepoint_map i] at hb
  exact hs.trans (measure_mono hb)

/-- A positive Euclidean-order lower bound on the actual smooth approximating
balls excludes zero volume ratio of their complete smooth pointed limit. No
ball-volume convergence hypothesis is supplied by the caller. -/
theorem pointed_limit_not_zero_volume_ratio_of_source_ball_lower
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {φ : ℕ → ℕ} (Φ : PointedRiemannianConvergenceMaps X P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hcomplete : MetricComplete P) {κ : ℝ} (hκ : 0 < κ)
    (hsource : ∀ A > 0, ∀ᶠ i in atTop,
      ENNReal.ofReal (κ * A ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
          (riemannianBallOf (X.obj (φ i)).metric (X.obj (φ i)).basepoint A)) :
    ¬ Tendsto (fun R : ℝ => riemannianVolumeMeasure I P.M P.metric
      (riemannianBallOf P.metric P.basepoint R) /
        ENNReal.ofReal (R ^ Module.finrank ℝ E)) atTop (𝓝 0) := by
  have hlower (R : ℝ) (hR : 0 < R) :
      ENNReal.ofReal (κ / (3 : ℝ) ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R) /
          ENNReal.ofReal (R ^ Module.finrank ℝ E) := by
    have hA : 0 < R/3 := by positivity
    have hk := pointed_limit_closed_ball_volume_lower Φ C hcanonical hcomplete hA (hsource _ hA)
    have hsub : riemannianClosedBallOf P.metric P.basepoint (2*(R/3)) ⊆
        riemannianBallOf P.metric P.basepoint R := by
      intro x hx
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
    have hb := hk.trans (measure_mono hsub)
    have he : κ * (R/3) ^ Module.finrank ℝ E =
        (κ / (3 : ℝ) ^ Module.finrank ℝ E) * R ^ Module.finrank ℝ E := by
      rw [div_pow]
      ring
    rw [he, ENNReal.ofReal_mul (by positivity)] at hb
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hR _)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr hb
  intro hzero
  have hle : ENNReal.ofReal (κ / (3 : ℝ) ^ Module.finrank ℝ E) ≤ 0 := by
    apply ge_of_tendsto hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hlower R hR
  exact (not_lt_of_ge hle) (ENNReal.ofReal_pos.mpr (by positivity))

end RicciFlow.VolumeDichotomy
