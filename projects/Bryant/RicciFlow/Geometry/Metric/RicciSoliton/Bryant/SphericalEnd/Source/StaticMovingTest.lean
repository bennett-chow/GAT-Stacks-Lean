/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiating a moving bounded test against a varying probability

The measure need only converge narrowly, and its derivative is used only on
the single test frozen at the time of differentiation. The derivative of the
test curve is taken in the uniform norm.
-/
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {X T : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Both the measure and the bounded continuous observable may vary. -/
theorem tendsto_integral_of_uniform_test_of_narrow {l : Filter T}
    {μ : T → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (hμ : Tendsto μ l (𝓝 ν))
    {f : T → X →ᵇ ℝ} {g : X →ᵇ ℝ} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun t => ∫ x, f t x ∂(μ t : Measure X)) l (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  have hsub : ∀ t, |(∫ x, f t x ∂(μ t : Measure X)) - ∫ x, g x ∂(μ t : Measure X)| ≤
      ‖f t - g‖ := by
    intro t
    rw [← integral_sub ((f t).integrable (μ := (μ t : Measure X)))
      (g.integrable (μ := (μ t : Measure X)))]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one,
      BoundedContinuousFunction.coe_sub, Pi.sub_apply] using
      norm_integral_le_of_norm_le_const (μ := (μ t : Measure X))
        (Eventually.of_forall fun x => (f t - g).norm_coe_le_norm x)
  have h0 := squeeze_zero (fun t => abs_nonneg _) hsub
    (show Tendsto (fun t => ‖f t - g‖) l (𝓝 0) by simpa only [← dist_eq_norm] using
      (tendsto_iff_dist_tendsto_zero.mp hf))
  have hz : Tendsto (fun t => (∫ x, f t x ∂(μ t : Measure X)) -
      ∫ x, g x ∂(μ t : Measure X)) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h0
  have hh := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt
    (x := ν)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hz.add (hh.tendsto.comp hμ)

/-- A moving-test chain rule for the weakly continuous source probabilities. -/
theorem hasDerivAt_integral_moving_test {μ : ℝ → ProbabilityMeasure X} {t d : ℝ}
    (hμ : ContinuousAt μ t) {b : ℝ → X →ᵇ ℝ} {b' : X →ᵇ ℝ} (hb : HasDerivAt b b' t)
    (hd : HasDerivAt (fun r => ∫ x, b t x ∂(μ r : Measure X)) d t) :
    HasDerivAt (fun r => ∫ x, b r x ∂(μ r : Measure X))
      ((∫ x, b' x ∂(μ t : Measure X)) + d) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hc := tendsto_integral_of_uniform_test_of_narrow
    (hμ.tendsto.mono_left nhdsWithin_le_nhds) hb.tendsto_slope
  apply (hc.add hd.tendsto_slope).congr'
  filter_upwards with r
  simp only [slope, vsub_eq_sub, BoundedContinuousFunction.coe_smul,
    BoundedContinuousFunction.coe_sub,
    smul_eq_mul, Pi.sub_apply, integral_const_mul,
    integral_sub ((b r).integrable (μ := (μ r : Measure X)))
      ((b t).integrable (μ := (μ r : Measure X)))]
  ring

end
end BryantBlueprint.SphericalEnd
