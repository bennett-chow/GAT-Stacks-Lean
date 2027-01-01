/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelVolumeTransfer

/-! # Positive tangent volume ratios from a retained reference ball

The comparison is performed on the actual complete smooth slices. Convergence
of their rescaled ball volumes to tangent ball volumes is an explicit input;
this file does not infer that input from convergence of metric-flow measures.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- Native Bishop--Gromov comparison passes a fixed positive reference-ball
volume to every rescaled tangent ball ratio. No convergence of kernel measures
is substituted for the explicit Riemannian ball-volume convergence premise. -/
theorem tangent_volume_ratio_lower_of_reference_ball
    (g : ℕ → SmoothRiemannianMetric I M) (z w : ℕ → M)
    (hc : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor (g i) y v v)
    {D r₀ v : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀)
    (hdist : ∀ i, riemannianEDistOf (I := I) (g i) (z i) (w i) ≤ ENNReal.ofReal D)
    (hvolume : ∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I M (g i) (riemannianBallOf (g i) (w i) r₀))
    (scale : ℕ → ℝ) (hscale : ∀ i, 0 < scale i)
    (hscaleZero : Tendsto scale atTop (𝓝 0)) (Θ : ℝ → ℝ≥0∞)
    (hlimit : ∀ A > 0, Tendsto (fun i =>
      riemannianVolumeMeasure I M (g i) (riemannianBallOf (g i) (z i) (scale i * A)) /
        ENNReal.ofReal ((scale i * A) ^ Module.finrank ℝ E)) atTop (𝓝 (Θ A))) :
    ∀ A > 0, ENNReal.ofReal v / ENNReal.ofReal ((D + r₀ + 1) ^ Module.finrank ℝ E) ≤
      Θ A := by
  intro A hA
  have hsmall : ∀ᶠ i in atTop, scale i * A ≤ D + r₀ + 1 := by
    have ht := hscaleZero.mul_const A
    have hp : 0 < D + r₀ + 1 := by linarith
    simpa only [zero_mul] using
      (ht.eventually (gt_mem_nhds (by simpa using hp))).mono (fun _ hi => hi.le)
  apply ge_of_tendsto (hlimit A hA)
  filter_upwards [hsmall] with i hi
  exact (ENNReal.div_le_div_right (hvolume i) _).trans
    (ball_volume_power_ratio_lower_of_reference_ball (g i) (hc i) (hRic i)
      (z i) (w i) hD hr₀ (hdist i) (mul_pos (hscale i) hA) hi)

/-- A positive reference-ball volume and bounded reference-center distance
exclude a zero asymptotic volume ratio for any tangent whose ball-volume
ratios are limits of the indicated actual smooth rescalings. -/
theorem tangent_not_zero_asymptotic_volume_ratio_of_reference_ball
    (g : ℕ → SmoothRiemannianMetric I M) (z w : ℕ → M)
    (hc : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i y, ∀ u : TangentSpace I y, 0 ≤ ricciTensor (g i) y u u)
    {D r₀ v : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀) (hv : 0 < v)
    (hdist : ∀ i, riemannianEDistOf (I := I) (g i) (z i) (w i) ≤ ENNReal.ofReal D)
    (hvolume : ∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I M (g i) (riemannianBallOf (g i) (w i) r₀))
    (scale : ℕ → ℝ) (hscale : ∀ i, 0 < scale i)
    (hscaleZero : Tendsto scale atTop (𝓝 0)) (Θ : ℝ → ℝ≥0∞)
    (hlimit : ∀ A > 0, Tendsto (fun i =>
      riemannianVolumeMeasure I M (g i) (riemannianBallOf (g i) (z i) (scale i * A)) /
        ENNReal.ofReal ((scale i * A) ^ Module.finrank ℝ E)) atTop (𝓝 (Θ A))) :
    ¬ Tendsto Θ atTop (𝓝 0) := by
  intro hzero
  have hlower := tangent_volume_ratio_lower_of_reference_ball g z w hc hRic hD hr₀
    hdist hvolume scale hscale hscaleZero Θ hlimit
  have hle : ENNReal.ofReal v /
      ENNReal.ofReal ((D + r₀ + 1) ^ Module.finrank ℝ E) ≤ 0 := by
    apply ge_of_tendsto hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    exact hlower A hA
  have hp : 0 < ENNReal.ofReal v /
      ENNReal.ofReal ((D + r₀ + 1) ^ Module.finrank ℝ E) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top
  exact (not_lt_of_ge hle) hp

end RicciFlow.VolumeDichotomy
