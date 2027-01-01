/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PotentialBalls
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # The finite volume-ratio limit is independent of its center

The only literature input needed for existence is a finite r⁻⁴V limit at one
center. The r±d ball sandwich transports that same real limit to every center.
Finite ball volumes are proved from the normalized shrinker before using toReal.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The unnormalized finite volume-ratio limit at a specified center. -/
def BallVolumeRatioLimit (g : SmoothRiemannianMetric I M) (o : M) (L : ℝ) : Prop :=
  Tendsto (fun r : ℝ =>
    (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toReal / r ^ 4)
    atTop (𝓝 L)

/-- A fixed additive shift of the volume argument preserves a finite fourth-power ratio limit. -/
theorem tendsto_shifted_fourth_volume_ratio (V : ℝ → ℝ) (c L : ℝ)
    (hlim : Tendsto (fun r => V r / r ^ 4) atTop (𝓝 L)) :
    Tendsto (fun r => V (r + c) / r ^ 4) atTop (𝓝 L) := by
  have hratio : Tendsto (fun r : ℝ => (r + c) / r) atTop (𝓝 1) := by
    have hh : Tendsto (fun r : ℝ => 1 + c / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have hh' : Tendsto (fun r : ℝ => 1 + c / r) atTop (𝓝 1) := by simpa using hh
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp
  have hshift : Tendsto (fun r : ℝ => r + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have hh : Tendsto (fun r : ℝ => V (r + c) / (r + c) ^ 4 * ((r + c) / r) ^ 4)
      atTop (𝓝 L) := by
    simpa using (hlim.comp hshift).mul (hratio.pow 4)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with r hr
  have hr0 : r ≠ 0 := ne_of_gt ((le_max_left 0 (-c)).trans_lt hr)
  have hrc : r + c ≠ 0 := by have := (le_max_right 0 (-c)).trans_lt hr; linarith
  field_simp

variable [ConnectedSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem ball_subset_ball_add_distance (g : SmoothRiemannianMetric I M)
    (o p : M) {r : ℝ} (hr : 0 < r) :
    riemannianBallOf g o r ⊆ riemannianBallOf g p
      (r + (riemannianEDistOf g o p).toReal) := by
  intro x hx
  have hfinite := riemannianEDistOf_ne_top g p o
  have htri := riemannianEDistOf_triangle g p o x
  have hlt : riemannianEDistOf g p o + riemannianEDistOf g o x <
      riemannianEDistOf g p o + ENNReal.ofReal r :=
    ENNReal.add_lt_add_left hfinite hx
  have hd : riemannianEDistOf g p o =
      ENNReal.ofReal (riemannianEDistOf g o p).toReal := by
    rw [riemannianEDistOf_comm g p o, ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g o p)]
  change riemannianEDistOf g p x < ENNReal.ofReal _
  calc
    riemannianEDistOf g p x ≤ _ := htri
    _ < _ := hlt
    _ = ENNReal.ofReal (r + (riemannianEDistOf g o p).toReal) := by
      rw [hd, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hr.le, add_comm]

variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

/-- The r±distance sandwich transports one finite asymptotic volume-ratio
limit to every center on the same normalized shrinker. -/
theorem ballVolumeRatioLimit_all_centers
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) {o : M} {L : ℝ}
    (hlim : BallVolumeRatioLimit g o L) : ∀ p : M, BallVolumeRatioLimit g p L := by
  intro p
  let d := (riemannianEDistOf g o p).toReal
  let V := fun r : ℝ => (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toReal
  have hlo := tendsto_shifted_fourth_volume_ratio V (-d) L hlim
  have hhi := tendsto_shifted_fourth_volume_ratio V d L hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (d + 1)] with r hr
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hr0 : 0 ≤ r := by linarith
    have hrd : 0 < r - d := by linarith
    have hsub : riemannianBallOf g o (r - d) ⊆ riemannianBallOf g p r := by
      have hradius : r - d + (riemannianEDistOf g o p).toReal = r := sub_add_cancel r d
      simpa only [hradius] using ball_subset_ball_add_distance g o p hrd
    have hvol := ENNReal.toReal_mono (shrinker_ball_volume_ne_top h p r) (measure_mono hsub)
    change V (r + -d) / r ^ 4 ≤ _
    dsimp [V] at *
    rw [← sub_eq_add_neg] at ⊢
    exact div_le_div_of_nonneg_right hvol (pow_nonneg hr0 _)
  · filter_upwards [eventually_gt_atTop (d + 1)] with r hr
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hr0 : 0 < r := by linarith
    have hsub : riemannianBallOf g p r ⊆ riemannianBallOf g o (r + d) := by
      simpa [d, riemannianEDistOf_comm g p o] using ball_subset_ball_add_distance g p o hr0
    have hvol := ENNReal.toReal_mono (shrinker_ball_volume_ne_top h o (r + d)) (measure_mono hsub)
    exact div_le_div_of_nonneg_right hvol (pow_nonneg hr0.le _)

end RicciFlow.VolumeDichotomy
