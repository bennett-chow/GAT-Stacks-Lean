/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeRecentering
import RicciFlow.Geometry.Comparison.CurvatureVolumeChart
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-!
# The checked static chart and scalar-curvature parts of the remaining bridge

All radii and volume constants are explicit functions of dimension and the
requested chart distortion. Almost-Euclidean isoperimetry is NOT asserted:
sharp Euclidean isoperimetry and chart area/volume transfer are supplied in
Geometry.Comparison.Isoperimetry and composed in EuclideanStaticReduction.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality

/-- Uniform positive volume at the rescaled selected centers for v0=omega_n/2. -/
def nearbyCurvatureVolumeLower (n : ℕ) : ℝ :=
  curvatureVolumeRecenteringFactor n *
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / 2

theorem nearbyCurvatureVolumeLower_pos (n : ℕ) : 0 < nearbyCurvatureVolumeLower n := by
  have hv : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_ball_pos volume _ (by norm_num)
  have hf : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    (measure_ball_lt_top (μ := volume)).ne
  have hreal := ENNReal.toReal_pos hv.ne' hf
  have hfac := curvatureVolumeRecenteringFactor_pos n
  unfold nearbyCurvatureVolumeLower
  positivity

/-- Canonical radius; no manifold, metric, center, duration or global cap occurs. -/
def nearbyCurvatureVolumeChartRadius (n : ℕ) (η : ℝ) (hη : 0 < η) : ℝ :=
  curvatureVolumeChartRadius n (nearbyCurvatureVolumeLower n) η hη

theorem nearbyCurvatureVolumeChartRadius_bounds {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) :
    0 < nearbyCurvatureVolumeChartRadius n η hη ∧
      nearbyCurvatureVolumeChartRadius n η hη ≤ 1 := by
  have h := curvatureVolumeChartRadius_bounds hn (nearbyCurvatureVolumeLower_pos n) hη
  exact ⟨h.1, h.2.1⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Every nearby selected center has the same controlled normal-chart radius.
The target is the genuine ambient ball for the rescaled metric 4g. -/
theorem normal_chart_at_nearby_center_of_initial_curvature_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p q : M)
    (hi : InitialCurvatureVolume g p 1 (1 / 2))
    (hq : q ∈ riemannianBallOf g p (1 / 4))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    let G := scaleMetric 4 (by norm_num) g
    let ρ := nearbyCurvatureVolumeChartRadius (Module.finrank ℝ E) η hη
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) ρ ∧ Φ.target = riemannianBallOf G q ρ ∧ Φ 0 = q ∧
      ∀ z ∈ Metric.ball (0 : E) ρ, ∀ w : E,
        (1 - η) ^ 2 * ‖w‖ ^ 2 ≤
          G.inner (Φ z) (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w) ∧
        G.inner (Φ z) (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w) ≤
          (1 + η) ^ 2 * ‖w‖ ^ 2 := by
  let n := Module.finrank ℝ E
  let omega := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have homega : omega ≠ ⊤ := (measure_ball_lt_top (μ := volume)).ne
  have hunit : ∀ x ∈ riemannianBallOf g p 1, curvatureNorm g x ≤ 1 := by
    simpa only [one_pow, div_one] using hi.1
  have hvol : ENNReal.ofReal (1 / 2 : ℝ) * omega ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p 1) := by
    simpa only [InitialCurvatureVolume, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.ofReal_one, one_pow, mul_one] using hi.2
  obtain ⟨hRm, hV⟩ := recentered_scaled_unit_curvature_volume g hc p q hunit hvol hq
  have hvEq : ENNReal.ofReal (nearbyCurvatureVolumeLower n) =
      ENNReal.ofReal (curvatureVolumeRecenteringFactor n) *
        (ENNReal.ofReal (1 / 2 : ℝ) * omega) := by
    rw [nearbyCurvatureVolumeLower,
      show curvatureVolumeRecenteringFactor n * omega.toReal / 2 =
        curvatureVolumeRecenteringFactor n * ((1 / 2 : ℝ) * omega.toReal) by ring,
      ENNReal.ofReal_mul (curvatureVolumeRecenteringFactor_pos n).le,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_toReal homega]
  exact exists_normal_chart_of_unit_curvature_volume _ (hc.scaleMetric 4 (by norm_num)) q
    (nearbyCurvatureVolumeLower_pos n) hη hη1 hRm (hvEq.symm ▸ hV)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
/-- The scalar part of InitialGeometry follows directly from full curvature,
once the fixed radius is at most 1/(n+1). This includes dimension zero. -/
theorem initial_scalar_lower_of_unit_curvature
    (g : SmoothRiemannianMetric I M) (p q : M) {r : ℝ} (hr : 0 < r)
    (hrdim : r ≤ 1 / ((Module.finrank ℝ E : ℝ) + 1))
    (hrhalf : r ≤ 1 / 2) (hq : q ∈ riemannianBallOf g p (1 / 4))
    (hRm : ∀ x ∈ riemannianBallOf g p 1, curvatureNorm g x ≤ 1) :
    ∀ x ∈ riemannianBallOf g q r, -(1 / r ^ 2) ≤ metricScalarAt g x := by
  intro x hx
  have hx1 := nearby_half_ball_subset_unit_ball g p q hq
    (riemannianBallOf_mono _ _ hrhalf hx)
  have hb := scalar_abs_le_rm g x
  change |metricScalarAt g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * curvatureNorm g x at hb
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hnr : (Module.finrank ℝ E : ℝ) * r ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < (Module.finrank ℝ E : ℝ) + 1)).mp hrdim
    nlinarith only [hh, hr]
  have hnrsq : (Module.finrank ℝ E : ℝ) ^ 2 * r ^ 2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hn hr.le) hnr 2
    simpa only [mul_pow, one_pow] using hh
  have hdim : (Module.finrank ℝ E : ℝ) ^ 2 ≤ 1 / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr hnrsq
  have hh := mul_le_mul_of_nonneg_left (hRm x hx1)
    (sq_nonneg (Module.finrank ℝ E : ℝ))
  simp only [mul_one] at hh
  have hscalar : |metricScalarAt g x| ≤ 1 / r ^ 2 := hb.trans (hh.trans hdim)
  exact (abs_le.mp hscalar).1

end RicciFlow.Pseudolocality
