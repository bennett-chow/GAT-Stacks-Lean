/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AVR

/-! # Sharp-radius comparison of shrinker sublevels and balls

The potential growth estimates implement the ball sandwich used in GSM235,
`GRS-Chap-4.tex`, Theorem `Thm AVR Exists` and equation
`P is Limit of Volume Ratios`. Volumes here are unnormalized.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A fixed additive error suffices in both directions, with the leading
radius exactly `r`. The extra unit makes the outer ball open. -/
theorem shrinker_potential_sublevel_ball_sandwich (h : FourDimensionalShrinker g f) :
    ∃ o : M, ∀ r : ℝ, Real.sqrt 8 < r →
      riemannianBallOf g o (r - Real.sqrt 8) ⊆ {x | f x < r ^ 2 / 4} ∧
      {x | f x < r ^ 2 / 4} ⊆ riemannianBallOf g o (r + 21) := by
  obtain ⟨o, ho⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer h.normalized
  refine ⟨o, ?_⟩
  intro r hr
  have hr0 : 0 < r := (Real.sqrt_nonneg 8).trans_lt hr
  constructor
  · intro x hx
    have hd := (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g o x)
      ENNReal.ofReal_ne_top).mpr hx
    rw [ENNReal.toReal_ofReal (by linarith)] at hd
    have hupper := normalizedGradientRicciSoliton_potential_le_sq_distance_of_isMinOn
      h.normalized ho x
    rw [h.dimension] at hupper
    norm_num only [Nat.cast_ofNat] at hupper
    have hs : 0 ≤ (riemannianEDistOf g o x).toReal + Real.sqrt 8 := by positivity
    have hsq := (sq_lt_sq₀ hs hr0.le).mpr (show
      (riemannianEDistOf g o x).toReal + Real.sqrt 8 < r by linarith)
    change f x < r ^ 2 / 4
    nlinarith
  · intro x hx
    change f x < r ^ 2 / 4 at hx
    have hlower := normalizedGradientRicciSoliton_sq_distance_le_potential_of_isMinOn
      h.normalized ho x
    rw [h.dimension] at hlower
    norm_num only [Nat.cast_ofNat] at hlower
    have hmax := le_max_left ((riemannianEDistOf g o x).toReal - 20) 0
    have hmax0 := le_max_right ((riemannianEDistOf g o x).toReal - 20) 0
    have hd : (riemannianEDistOf g o x).toReal < r + 21 := by
      have hm : max ((riemannianEDistOf g o x).toReal - 20) 0 < r := by
        apply (sq_lt_sq₀ hmax0 hr0.le).mp
        nlinarith
      linarith
    change riemannianEDistOf g o x < ENNReal.ofReal (r + 21)
    apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g o x)
      ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ r + 21)] using hd

/-- Potential sublevels have finite volume, so their real volumes retain all mass. -/
theorem shrinker_potential_sublevel_volume_ne_top
    (h : normalizedGradientRicciSoliton g f) (t : ℝ) :
    riemannianVolumeMeasure I M g {x | f x < t} ≠ ⊤ := by
  have hesc := (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop h)
    |>.eventually_gt_atTop t
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hesc
  have hsub : {x | f x < t} ⊆ K := by
    intro x hx
    by_contra hnot
    exact (not_lt_of_ge (le_of_lt (show f x < t from hx))) (show t < f x from hout hnot)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hsub)

/-- A radial potential-volume limit gives the same ball-volume limit. -/
theorem ballVolumeRatioLimit_of_potential_sublevel_limit
    (h : FourDimensionalShrinker g f) {L : ℝ}
    (hlim : Tendsto (fun r : ℝ =>
      (riemannianVolumeMeasure I M g {x | f x < r ^ 2 / 4}).toReal / r ^ 4)
      atTop (𝓝 L)) : ∃ o : M, BallVolumeRatioLimit g o L := by
  obtain ⟨o, hsand⟩ := shrinker_potential_sublevel_ball_sandwich h
  let V := fun r : ℝ =>
    (riemannianVolumeMeasure I M g {x | f x < r ^ 2 / 4}).toReal
  refine ⟨o, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_shifted_fourth_volume_ratio V (-21) L hlim)
    (tendsto_shifted_fourth_volume_ratio V (Real.sqrt 8) L hlim)
  · filter_upwards [eventually_gt_atTop (21 + Real.sqrt 8)] with r hr
    have hr0 : 0 ≤ r := by linarith [Real.sqrt_nonneg 8]
    have hs := (hsand (r - 21) (by linarith)).2
    have hsub : {x | f x < (r + -21) ^ 2 / 4} ⊆ riemannianBallOf g o r := by
      have heq : r + -21 + 21 = r := by ring
      simpa only [heq, sub_eq_add_neg] using hs
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (shrinker_ball_volume_ne_top h.normalized o r)
        (measure_mono hsub)) (pow_nonneg hr0 _)
  · filter_upwards [eventually_gt_atTop (21 + Real.sqrt 8)] with r hr
    have hr0 : 0 ≤ r := by linarith [Real.sqrt_nonneg 8]
    have hs := (hsand (r + Real.sqrt 8) (by linarith [Real.sqrt_nonneg 8])).1
    have hsub : riemannianBallOf g o r ⊆ {x | f x < (r + Real.sqrt 8) ^ 2 / 4} := by
      simpa only [add_sub_cancel_right] using hs
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (shrinker_potential_sublevel_volume_ne_top h.normalized _)
        (measure_mono hsub)) (pow_nonneg hr0 _)
/-- The normalization `f ≈ r²/4` contributes the four-dimensional factor 16. -/
theorem ballVolumeRatioLimit_of_time_potential_sublevel_limit
    (h : FourDimensionalShrinker g f) {C : ℝ}
    (hlim : Tendsto (fun t : ℝ =>
      (riemannianVolumeMeasure I M g {x | f x < t}).toReal / t ^ 2)
      atTop (𝓝 C)) : ∃ o : M, BallVolumeRatioLimit g o (C / 16) := by
  apply ballVolumeRatioLimit_of_potential_sublevel_limit h
  have htime : Tendsto (fun r : ℝ => r ^ 2 / 4) atTop atTop := by
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hscaled := (hlim.comp htime).div_const 16
  apply hscaled.congr'
  filter_upwards [] with r
  dsimp only [Function.comp_apply]
  rw [div_div]
  congr 1
  ring
end RicciFlow.VolumeDichotomy
