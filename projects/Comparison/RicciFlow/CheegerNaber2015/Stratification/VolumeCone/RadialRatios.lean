/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.Geometry
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.ModelCurvatureLimit

/-! Original volume ratios between arbitrary radii in a pinched Bishop–Gromov window. -/

noncomputable section

open Manifold MeasureTheory Filter Set
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open BonnetMyers DifferentialGeometry.Integral.Measure

/-- Shrinking both radii in hyperbolic space gives their exact Euclidean power ratio. -/
theorem tendsto_modelVolume_ratio_at_shrinking_scales {ι : Type*} {l : Filter ι}
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {t : ι → ℝ}
    (ht : ∀ᶠ i in l, 0 < t i) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => modelVolume (-1) n (t i * b) / modelVolume (-1) n (t i * a))
      l (𝓝 ((b / a) ^ n)) := by
  have h := tendsto_hyperbolicRadialVolume_ratio_zero (n - 1) ha hb t (ht.mono fun _ => le_of_lt)
    hlim
  rw [Nat.sub_add_cancel hn] at h
  apply h.congr'
  filter_upwards [ht] with i hi
  have hscale (u : ℝ) : modelVolume (-1) n (t i * u) =
      t i ^ n * ((n : ℝ) * euclideanUnitBallVolume n * hyperbolicRadialVolume (t i) (n - 1) u) := by
    simpa only [div_self hi.ne', one_pow, modelVolume_neg_sq (t i) n u hi.le, mul_assoc] using
      modelVolume_neg_sq_scale (t i) (t i) u n hi.le hi hn
  rw [hscale, hscale]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [hi.ne', hn'.ne', (euclideanUnitBallVolume_pos n).ne',
    (hyperbolicRadialVolume_pos hi.le ha).ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- Exact multiplicative factor comparing the genuine and model ball ratios. -/
theorem ball_volume_ratio_eq_model_mul_exp_log_drop (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (x : M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let V := fun r => (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r)
    let B := modelVolume (-1) (Module.finrank ℝ E)
    V b / V a = B b / B a * Real.exp (logVolumeRatio g 1 x a - logVolumeRatio g 1 x b) := by
  intro V B
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hB {r : ℝ} (hr : 0 < r) : 0 < B r := modelVolume_pos hn hr ⟨hr.le, by norm_num⟩
  have hV {r : ℝ} (hr : 0 < r) : 0 < V r := riemannianBall_volume_real_pos g hg x hr
  change _ = _ * Real.exp (-Real.log (V a / B a) - -Real.log (V b / B b))
  rw [show -Real.log (V a / B a) - -Real.log (V b / B b) =
    Real.log (V b / B b) - Real.log (V a / B a) by ring, Real.exp_sub,
    Real.exp_log (div_pos (hV hb) (hB hb)), Real.exp_log (div_pos (hV ha) (hB ha))]
  field_simp [(hB ha).ne', (hB hb).ne', (hV ha).ne']

/-- Pinching at the two ends controls the difference on the whole window, in either order. -/
theorem abs_logVolumeRatio_sub_le_of_window (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (x : M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {l u a b δ : ℝ} (hl : 0 < l) (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hδ : logVolumeRatio g 1 x u - logVolumeRatio g 1 x l ≤ δ) :
    |logVolumeRatio g 1 x a - logVolumeRatio g 1 x b| ≤ δ := by
  have H := logVolumeRatio_monotoneOn g hg (δ := 1) zero_le_one
    (by simpa using hRic) x
  have A := H hl (hl.trans_le ha.1) ha.1
  have B := H hl (hl.trans_le hb.1) hb.1
  have C := H (hl.trans_le ha.1) (hl.trans_le (ha.1.trans ha.2)) ha.2
  have D := H (hl.trans_le hb.1) (hl.trans_le (hb.1.trans hb.2)) hb.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
