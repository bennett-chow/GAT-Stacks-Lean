/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineNormalizedEntropyCutoff
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformLimitSquareMoment

/-! # A uniform error for removing the low-density entropy cutoff

The square moment of the true transition measure bounds the signed truncation
error uniformly over poles and heat ages. Only the density-weighted observable
is used on the zero set of the kernel.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The truncated observable in potential coordinates induces exactly the
physical volume density, including where the heat kernel vanishes. -/
theorem closedLine_truncated_nash_in_potential_coordinates {c z : ℝ} (hc : 0 < c)
    (hz : 0 ≤ z) (δ : ℝ) :
    let f := -Real.log (c * z)
    (positiveSourceTimeTransition δ δ (Real.exp (-f)) * f) * z =
      closedLineTruncatedNashDensity δ c z := by
  intro f
  rcases hz.eq_or_lt with rfl | h
  · simp [closedLineTruncatedNashDensity]
  · simp only [f, neg_neg, Real.exp_log (mul_pos hc h), closedLineTruncatedNashDensity, mul_assoc]

/-- A square moment at most B bounds the truncation error by B/L whenever
the cutoff is already one at exp(-L). The threshold is independent of the
measure or the pole and applies to noncompact slices. -/
theorem closedLine_uniform_nash_truncation_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (hF : MemLp F 2 μ)
    {B L δ : ℝ} (budget : (∫ x, F x ^ 2 ∂μ) ≤ B) (hL : 0 < L) (hδ : 0 < δ)
    (small : δ + δ ≤ Real.exp (-L)) :
    |(∫ x, positiveSourceTimeTransition δ δ (Real.exp (-F x)) * F x ∂μ) -
      ∫ x, F x ∂μ| ≤ B / L := by
  let θ x := positiveSourceTimeTransition δ δ (Real.exp (-F x))
  have range (x : X) : θ x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hm : AEStronglyMeasurable θ μ :=
    (positiveSourceTimeTransition_contDiff δ δ).continuous.comp_aestronglyMeasurable
      (Real.continuous_exp.comp_aestronglyMeasurable hF.aestronglyMeasurable.neg)
  have hi : Integrable F μ := hF.integrable (by norm_num)
  have trunc : Integrable (fun x => θ x * F x) μ :=
    hi.bdd_mul (c := 1) hm (.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (range x).1] using (range x).2)
  have err (x : X) : |θ x * F x - F x| ≤ F x ^ 2 / L := by
    by_cases hx : F x ≤ L
    · have ht : θ x = 1 := positiveSourceTimeTransition_one hδ
        (small.trans (Real.exp_le_exp.mpr (neg_le_neg hx)))
      rw [ht, one_mul, sub_self, abs_zero]
      positivity
    · have above : L < F x := lt_of_not_ge hx
      have pos := hL.trans above
      rw [← sub_one_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr (range x).2), abs_of_pos pos,
        le_div_iff₀ hL]
      have coef : -(θ x - 1) ≤ 1 := by linarith [(range x).1]
      calc
        -(θ x - 1) * F x * L ≤ (1 * F x) * L := by gcongr
        _ ≤ F x ^ 2 := by simpa only [one_mul, pow_two] using
            mul_le_mul_of_nonneg_left above.le pos.le
  calc
    _ = |∫ x, θ x * F x - F x ∂μ| := congrArg abs (integral_sub trunc hi).symm
    _ ≤ ∫ x, |θ x * F x - F x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, F x ^ 2 / L ∂μ := integral_mono (trunc.sub hi).abs (hF.integrable_sq.div_const L) err
    _ = (∫ x, F x ^ 2 ∂μ) / L := integral_div _ _
    _ ≤ B / L := div_le_div_of_nonneg_right budget hL.le

end RicciFlow.VolumeDichotomy
