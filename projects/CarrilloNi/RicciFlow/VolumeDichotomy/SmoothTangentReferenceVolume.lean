/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SmoothTangentBallVolume
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Actual scalar rescalings and reference balls produce a positive volume
ratio in any complete smooth pointed limit. The proof derives the required
ball bounds by Bishop--Gromov and uses native smooth-volume convergence. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section FixedManifold
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
/-- Exact metric-ball and volume scaling for the actual length scale ℓ. -/
theorem length_rescaled_ball_volume
    (g : SmoothRiemannianMetric I M) (z : M) {ℓ : ℝ} (hℓ : 0 < ℓ) (A : ℝ) :
    riemannianVolumeMeasure I M (scaleMetric ((ℓ⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hℓ)) g)
      (riemannianBallOf (scaleMetric ((ℓ⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hℓ)) g) z A) =
      ENNReal.ofReal (ℓ⁻¹) ^ Module.finrank ℝ E *
        riemannianVolumeMeasure I M g (riemannianBallOf g z (ℓ*A)) := by
  have hrad : Real.sqrt ((ℓ⁻¹)^2) * (ℓ*A) = A := by
    rw [Real.sqrt_sq (inv_pos.mpr hℓ).le, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  have hb := riemannianBallOf_scaleMetric ((ℓ⁻¹)^2)
    (sq_pos_of_pos (inv_pos.mpr hℓ)) g z (ℓ*A)
  rw [hrad] at hb
  rw [hb, volume_scale_apply, Real.sqrt_sq (inv_pos.mpr hℓ).le]

omit [CompleteSpace E] in
/-- Native Bishop--Gromov about an actual reference point gives a uniform
Euclidean-order ball bound after genuine length rescaling. -/
theorem length_rescaled_ball_lower_of_reference
    (g : SmoothRiemannianMetric I M) (z w : M) (hc : RiemannianMetricComplete g)
    (hRic : ∀ y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor g y v v)
    {D r₀ v ℓ A : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hv : 0 < v)
    (hdist : riemannianEDistOf g z w ≤ ENNReal.ofReal D)
    (hvolume : ENNReal.ofReal v ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g w r₀))
    (hℓ : 0 < ℓ) (hA : 0 < A) (hsmall : ℓ*A ≤ D+r₀+1) :
    ENNReal.ofReal ((v / (D+r₀+1)^Module.finrank ℝ E) * A^Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M (scaleMetric ((ℓ⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hℓ)) g)
        (riemannianBallOf (scaleMetric ((ℓ⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr hℓ)) g) z A) := by
  let κ := v / (D+r₀+1)^Module.finrank ℝ E
  have houter : 0 < D+r₀+1 := by linarith
  have hκ : 0 < κ := div_pos hv (pow_pos houter _)
  have hbg : ENNReal.ofReal κ ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g z (ℓ*A)) /
        ENNReal.ofReal ((ℓ*A)^Module.finrank ℝ E) := by
    change ENNReal.ofReal (v / (D+r₀+1)^Module.finrank ℝ E) ≤ _
    rw [ENNReal.ofReal_div_of_pos (pow_pos houter _)]
    exact (ENNReal.div_le_div_right hvolume _).trans
      (ball_volume_power_ratio_lower_of_reference_ball g hc hRic z w hD hr₀
        hdist (mul_pos hℓ hA) hsmall)
  have hm := (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos hℓ hA) _)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hbg
  have hm' := mul_le_mul' (le_rfl (a := ENNReal.ofReal (ℓ⁻¹)^Module.finrank ℝ E)) hm
  have hcoef : ENNReal.ofReal (ℓ⁻¹)^Module.finrank ℝ E *
      (ENNReal.ofReal κ * ENNReal.ofReal ((ℓ*A)^Module.finrank ℝ E)) =
      ENNReal.ofReal (κ * A^Module.finrank ℝ E) := by
    rw [← ENNReal.ofReal_pow (inv_pos.mpr hℓ).le,
      ← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hℓ).le _)]
    congr 1
    calc (ℓ⁻¹)^Module.finrank ℝ E * (κ * (ℓ*A)^Module.finrank ℝ E) =
        κ * ((ℓ⁻¹)*(ℓ*A))^Module.finrank ℝ E := by rw [mul_pow]; ring
      _ = κ * A^Module.finrank ℝ E := by
        rw [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  rw [hcoef] at hm'
  rw [length_rescaled_ball_volume g z hℓ A]
  exact hm'
end FixedManifold

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) : BorelSpace P.M := ⟨rfl⟩

/-- Actual scalar-rescaled pointed source manifolds. -/
def lengthRescaledPointedSequence (X : PointedRiemannianSeq.{u, uE, uH} I)
    (ℓ : ℕ → ℝ) (hℓ : ∀ i, 0 < ℓ i) : PointedRiemannianSeq.{u, uE, uH} I where
  obj i := (X.obj i).scaleMetric (((ℓ i)⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr (hℓ i)))

/-- Complete actual smooth limits of these rescaled manifolds cannot have zero
AVR when a positive reference ball remains a bounded original distance away.
The caller supplies genuine smooth convergence maps, not volume convergence. -/
theorem smooth_tangent_not_zero_volume_ratio_of_reference_ball
    (X : PointedRiemannianSeq.{u, uE, uH} I) (w : ∀ i, (X.obj i).M)
    (hc : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (hRic : ∀ i y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor (X.obj i).metric y v v)
    {D r₀ v : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hv : 0 < v)
    (hdist : ∀ i, riemannianEDistOf (X.obj i).metric (X.obj i).basepoint (w i) ≤
      ENNReal.ofReal D)
    (hvolume : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric
      (riemannianBallOf (X.obj i).metric (w i) r₀))
    (ℓ : ℕ → ℝ) (hℓ : ∀ i, 0 < ℓ i) (hzero : Tendsto ℓ atTop (𝓝 0))
    {P : PointedRiemannianManifold.{u, uE, uH} I} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (Φ : PointedRiemannianConvergenceMaps (lengthRescaledPointedSequence X ℓ hℓ) P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hcomplete : MetricComplete P) :
    ¬ Tendsto (fun R : ℝ => riemannianVolumeMeasure I P.M P.metric
      (riemannianBallOf P.metric P.basepoint R) /
        ENNReal.ofReal (R^Module.finrank ℝ E)) atTop (𝓝 0) := by
  apply pointed_limit_not_zero_volume_ratio_of_source_ball_lower Φ C hcanonical hcomplete
    (κ := v / (D+r₀+1)^Module.finrank ℝ E) (div_pos hv (pow_pos (by linarith) _))
  intro A hA
  have hs : ∀ᶠ i in atTop, ℓ (φ i)*A ≤ D+r₀+1 := by
    have ht := (hzero.comp hφ.tendsto_atTop).mul_const A
    have he : ∀ᶠ i in atTop, ℓ (φ i)*A < D+r₀+1 :=
      ht.eventually (gt_mem_nhds (by simpa using (show 0 < D+r₀+1 by linarith)))
    exact he.mono (fun _ hi => hi.le)
  filter_upwards [hs] with i hi
  exact length_rescaled_ball_lower_of_reference (X.obj (φ i)).metric (X.obj (φ i)).basepoint
    (w (φ i)) (hc (φ i)) (hRic (φ i)) hD hr₀ hv (hdist (φ i)) (hvolume (φ i)) (hℓ (φ i)) hA hi

end RicciFlow.VolumeDichotomy
