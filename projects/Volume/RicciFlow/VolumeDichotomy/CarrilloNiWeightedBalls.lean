/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CarrilloNiAVR
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Integrable inverse-square potential weights force four-dimensional ball-volume decay. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance weightedBallsMeasurable : MeasurableSpace M := borel M
private local instance weightedBallsBorel : BorelSpace M := ⟨rfl⟩

/-- The potential-growth estimate gives a uniform domination of normalized ball indicators. -/
private theorem ball_inverse_fourth_le_potential_weight
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o x : M) {R : ℝ}
    (hR : 1 ≤ R) (ho : 2 * Real.sqrt (f o) ≤ R)
    (hx : x ∈ riemannianBallOf g o R) :
    (R ^ 4)⁻¹ ≤ 25 * ((4 + f x) ^ 2)⁻¹ := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hd : 0 ≤ (riemannianEDistOf g o x).toReal := ENNReal.toReal_nonneg
  have hdR : (riemannianEDistOf g o x).toReal < R := by
    exact ENNReal.toReal_lt_of_lt_ofReal hx
  have hp := normalizedGradientRicciSoliton_potential_le_sq_distance h o x
  have hsum : (riemannianEDistOf g o x).toReal + 2 * Real.sqrt (f o) ≤ 2 * R := by
    linarith
  have hsum0 : 0 ≤ (riemannianEDistOf g o x).toReal + 2 * Real.sqrt (f o) := by positivity
  have hsq := (sq_le_sq₀ hsum0 (by positivity : 0 ≤ 2 * R)).2 hsum
  have hfx : f x ≤ R ^ 2 := by nlinarith
  have hf0 := normalizedGradientRicciSoliton_potential_nonneg h x
  have hq : 0 < (4 + f x) ^ 2 := sq_pos_of_pos (by linarith)
  have hR4 : 0 < R ^ 4 := pow_pos hRpos _
  have hupper : 4 + f x ≤ 5 * R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have hupper2 := (sq_le_sq₀ (by linarith : 0 ≤ 4 + f x)
    (by positivity : 0 ≤ 5 * R ^ 2)).2 hupper
  have hineq : (4 + f x) ^ 2 ≤ 25 * R ^ 4 := by nlinarith
  have hh : (1 : ℝ) / R ^ 4 ≤ 25 / (4 + f x) ^ 2 :=
    (div_le_div_iff₀ hR4 hq).2 (by simpa using hineq)
  simpa only [one_div, div_eq_mul_inv, one_mul] using hh

/-- Dominated convergence converts potential-weight integrability to the genuine ball ratio. -/
theorem normalizedGradientRicciSoliton_zeroAVR_of_integrable_potential_weight
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hw : Integrable (fun x => ((4 + f x) ^ 2)⁻¹) (riemannianVolumeMeasure I M g))
    (o : M) :
    Tendsto (fun R : ℝ => riemannianVolumeMeasure I M g (riemannianBallOf g o R) /
      ENNReal.ofReal (R ^ Module.finrank ℝ E)) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let F : ℝ → M → ℝ≥0∞ := fun R => (riemannianBallOf g o R).indicator
    (fun _ => ENNReal.ofReal ((R ^ 4)⁻¹))
  let b : M → ℝ := fun x => 25 * ((4 + f x) ^ 2)⁻¹
  have hb : Integrable b μ := hw.const_mul 25
  have hb0 : ∀ x, 0 ≤ b x := fun x => mul_nonneg (by norm_num) (inv_nonneg.mpr (sq_nonneg _))
  have hball (R : ℝ) : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt
      (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (I := I) g o)
      continuous_const).measurableSet
  have hzero : Tendsto (fun R : ℝ => ENNReal.ofReal ((R ^ 4)⁻¹)) atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 4
    have hi' : Tendsto (fun R : ℝ => (R ^ 4)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow (by decide : 4 ≠ 0)] using hi
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hi'
  have hD := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := fun _ => 0) (fun x => ENNReal.ofReal (b x))
    (Eventually.of_forall fun R => measurable_const.indicator (hball R))
    (by
      filter_upwards [eventually_ge_atTop (max 1 (2 * Real.sqrt (f o)))] with R hR
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ riemannianBallOf g o R
        · simp only [F, indicator_of_mem hx]
          apply ENNReal.ofReal_le_ofReal
          exact ball_inverse_fourth_le_potential_weight h o x (le_max_left _ _ |>.trans hR)
            (le_max_right _ _ |>.trans hR) hx
        · simp only [F, indicator_of_notMem hx]
          exact bot_le)
    ((lintegral_ofReal_ne_top_iff_integrable hb.aestronglyMeasurable
      (Eventually.of_forall hb0)).2 hb)
    (Eventually.of_forall fun x => by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      · intro R
        exact (show (0 : ℝ≥0∞) ≤ F R x from bot_le)
      · intro R
        change F R x ≤ ENNReal.ofReal ((R ^ 4)⁻¹)
        by_cases hx : x ∈ riemannianBallOf g o R
        · exact le_of_eq (indicator_of_mem hx _)
        · rw [show F R x = 0 from indicator_of_notMem hx _]
          exact bot_le)
  simp only [lintegral_zero] at hD
  apply hD.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp only [F]
  rw [lintegral_indicator_const (hball R), hdim, ENNReal.ofReal_inv_of_pos (pow_pos hR 4)]
  simp only [div_eq_mul_inv, mul_comm, μ]

end RicciFlow.VolumeDichotomy
