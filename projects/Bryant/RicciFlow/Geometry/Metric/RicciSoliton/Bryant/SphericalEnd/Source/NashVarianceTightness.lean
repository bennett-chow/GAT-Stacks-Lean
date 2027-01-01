/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashVaryingMeasure
import Mathlib.Probability.Moments.Variance

/-! # A weakly convergent family with bounded variances has bounded means

The test 1/(1+|x|) is everywhere positive and bounded; its product with |x|
is at most one. Its integral detects escape of the means and supplies a quantitative
bound independent of the underlying probability spaces.
-/
open Set Filter MeasureTheory ProbabilityTheory Topology
noncomputable section
namespace BryantBlueprint

/-- A bounded positive test detecting escape of probability to infinity on the line. -/
def reciprocalWeight (t : ℝ) : ℝ := (1 + |t|)⁻¹

theorem reciprocalWeight_pos (t : ℝ) : 0 < reciprocalWeight t :=
  inv_pos.mpr (by positivity)

theorem reciprocalWeight_le_one (t : ℝ) : reciprocalWeight t ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by have := abs_nonneg t; linarith)

theorem continuous_reciprocalWeight : Continuous reciprocalWeight := by
  apply (continuous_const.add continuous_abs).inv₀
  intro t
  exact (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'

private theorem weighted_mean_bound (m t : ℝ) :
    |m| * reciprocalWeight t ≤ 2 + (t-m)^2 := by
  have h₁ : |t| * reciprocalWeight t ≤ 1 := by
    rw [reciprocalWeight, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h₂ := mul_le_mul_of_nonneg_left (reciprocalWeight_le_one t) (abs_nonneg (m-t))
  rw [mul_one, abs_sub_comm m t] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (show |m| ≤ |t| + |m-t| by simpa [add_comm] using abs_sub_le m t 0)
    (reciprocalWeight_pos t).le
  rw [add_mul, abs_sub_comm m t] at h₃
  have hs := sq_nonneg (|t-m| - 1)
  rw [sub_sq, sq_abs] at hs
  nlinarith only [h₁,h₂,h₃,hs,sq_nonneg (t-m)]

/-- A lower bound on the integral of the reciprocal weight, together with the
centered variance bound, gives a bound on both signs of the mean. -/
theorem abs_integral_le_of_reciprocalWeight_variance {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (w : X → ℝ) (hw : MemLp w 2 μ.toMeasure)
    {η V : ℝ} (hη : 0 < η) (hwgt : η ≤ ∫ x, reciprocalWeight (w x) ∂μ)
    (hv : variance w μ.toMeasure ≤ V) : |∫ x, w x ∂μ| ≤ (2+V)/η := by
  let m := ∫ x, w x ∂μ
  let g := fun x => reciprocalWeight (w x)
  have hg : Integrable g μ.toMeasure := Integrable.of_bound
    (continuous_reciprocalWeight.measurable.comp_aemeasurable hw.aemeasurable).aestronglyMeasurable
    1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (reciprocalWeight_pos (w x))]
      exact reciprocalWeight_le_one _)
  have hs : Integrable (fun x => (w x-m)^2) μ.toMeasure :=
    (hw.sub (memLp_const m)).integrable_sq
  have hh := integral_mono (hg.const_mul |m|) ((integrable_const 2).add hs)
    (fun x => weighted_mean_bound m (w x))
  have hlin : |m| * (∫ x, g x ∂μ) ≤ 2 + variance w μ.toMeasure := by
    simpa only [integral_const_mul, integral_add (integrable_const 2) hs,
      integral_const, probReal_univ, one_smul, variance_eq_integral hw.aemeasurable, g, m,
      Pi.add_apply] using hh
  exact (le_div_iff₀ hη).mpr ((mul_le_mul_of_nonneg_left hwgt (abs_nonneg _)).trans
    (hlin.trans (by linarith only [hv])))

/-- An integrable real random variable has strictly positive reciprocal-weight mean. -/
theorem integral_reciprocalWeight_pos {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    {w : X → ℝ} (hw : AEMeasurable w μ.toMeasure) :
    0 < ∫ x, reciprocalWeight (w x) ∂μ := by
  have hi : Integrable (fun x => reciprocalWeight (w x)) μ.toMeasure := Integrable.of_bound
    (continuous_reciprocalWeight.measurable.comp_aemeasurable hw).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (reciprocalWeight_pos (w x))]
      exact reciprocalWeight_le_one _)
  apply (integral_pos_iff_support_of_nonneg (fun x => (reciprocalWeight_pos (w x)).le) hi).2
  rw [show Function.support (fun x => reciprocalWeight (w x)) = univ from
    eq_univ_of_forall fun x => (reciprocalWeight_pos (w x)).ne', measure_univ]
  exact zero_lt_one

end BryantBlueprint
