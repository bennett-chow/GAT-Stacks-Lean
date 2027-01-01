/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Geometry
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Balls and potential sublevels on a normalized shrinker

The upper distance estimate at an arbitrary center gives the inclusion needed
at the end of §1 of `VolumeDichotomy02.tex`. Properness of the potential also
ensures that conversion to real ball volumes in the AVR formula loses no mass.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ball-to-sublevel inclusion holds simultaneously at every center.
The constant is allowed to depend on the potential at that center. -/
theorem ball_subset_potential_sublevel (h : normalizedGradientRicciSoliton g f) (o : M) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 1 ≤ r →
      riemannianBallOf g o r ⊆ {x | f x ≤ A * r ^ 2} := by
  let b := 2 * Real.sqrt (f o)
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨(1 + b) ^ 2, by nlinarith [sq_nonneg b], ?_⟩
  intro r hr x hx
  have hdist := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (show riemannianEDistOf g o x ≤ ENNReal.ofReal r from le_of_lt hx)
  rw [ENNReal.toReal_ofReal (by linarith)] at hdist
  have hu : (riemannianEDistOf g o x).toReal + b ≤ (1 + b) * r := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hr)]
  have hsq := (sq_le_sq₀ (add_nonneg ENNReal.toReal_nonneg hb) (by positivity)).mpr hu
  have hpot := normalizedGradientRicciSoliton_potential_le_sq_distance h o x
  change f x ≤ (1 + b) ^ 2 * r ^ 2
  change f x ≤ 1 / 4 * ((riemannianEDistOf g o x).toReal + b) ^ 2 at hpot
  rw [mul_pow] at hsq
  nlinarith [sq_nonneg ((riemannianEDistOf g o x).toReal + b)]

/-- Every open ball has finite volume, including the small radii in the
positive-volume-ratio branch's finite-ball clause. -/
theorem shrinker_ball_volume_ne_top [NeZero (Module.finrank ℝ E)]
    (h : normalizedGradientRicciSoliton g f) (o : M) (r : ℝ) :
    riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ ⊤ := by
  obtain ⟨A, _, hball⟩ := ball_subset_potential_sublevel h o
  let R := max 1 r
  have hincl := (riemannianBallOf_mono g o (le_max_right 1 r)).trans
    (hball R (le_max_left 1 r))
  have hesc := (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop h)
    |>.eventually_gt_atTop (A * R ^ 2)
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hesc
  have hsub : {x | f x ≤ A * R ^ 2} ⊆ K := by
    intro x hx
    by_contra hnot
    exact (not_lt_of_ge (show f x ≤ A * R ^ 2 from hx)) (hout hnot)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact ne_top_of_le_ne_top (hK.measure_lt_top.ne) (measure_mono (hincl.trans hsub))

end RicciFlow.VolumeDichotomy
