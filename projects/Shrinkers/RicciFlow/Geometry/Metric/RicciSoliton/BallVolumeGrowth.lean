/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.BallSublevelComparison
import Mathlib.Topology.Algebra.Order.Field

/-! # Linear potential-volume bounds imply quadratic ball-volume bounds -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An eventual linear bound on actual potential-sublevel volumes implies
an eventual quadratic upper bound on balls, with one coefficient for every
center. The sufficiently large radius may depend on the center. -/
theorem normalizedGradientRicciSoliton_exists_quadratic_ball_bound_of_linear_sublevel_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {b A : ℝ}
    (hV : ∀ s ≥ b, (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s}
      ≤ A * (s + 1)) :
    ∃ K > 0, ∀ p : M, ∀ᶠ r : ℝ in atTop,
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g p r)
        ≤ K * r ^ 2 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  obtain ⟨o, ho⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer hsol
  refine ⟨2 * (|A| + 1), by positivity, ?_⟩
  intro p
  let D := (riemannianEDistOf g o p).toReal
  let c := D + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))
  let q : ℝ → ℝ := fun r => (r + c) ^ 2 / 4
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := add_nonneg hD (Real.sqrt_nonneg _)
  have hq : Tendsto q atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop c tendsto_id))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop c,
    eventually_gt_atTop (5 * (Module.finrank ℝ E : ℝ)), hq.eventually_ge_atTop b]
    with r hr1 hrc hrn hrq
  have hb := normalizedGradientRicciSoliton_ball_volume_sublevel_bounds hsol ho
    (show 5 * (Module.finrank ℝ E : ℝ) < r + D by linarith)
  have hballs := measureReal_mono (riemannianBallOf_subset_add_distance g p o r)
    (normalizedGradientRicciSoliton_volume_ball_ne_top hsol o (r + D))
  have hupper : μ.real (riemannianBallOf g p r) ≤ μ.real {x | f x < q r} := by
    exact hballs.trans (by simpa only [q, c, add_assoc] using hb.2)
  have hq0 : 0 ≤ q r := by dsimp [q]; positivity
  have hquad : q r + 1 ≤ 2 * r ^ 2 := by
    dsimp [q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hrc) (show 0 ≤ 3 * r + c by linarith),
      sq_nonneg (r - 1)]
  calc
    μ.real (riemannianBallOf g p r) ≤ μ.real {x | f x < q r} := hupper
    _ ≤ A * (q r + 1) := hV _ hrq
    _ ≤ |A| * (q r + 1) := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    _ ≤ |A| * (2 * r ^ 2) := mul_le_mul_of_nonneg_left hquad (abs_nonneg A)
    _ ≤ 2 * (|A| + 1) * r ^ 2 := by nlinarith [sq_nonneg r]

end DifferentialGeometry.Geometry
