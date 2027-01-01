/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Integral Cauchy--Schwarz inequalities

The scalar squared-integral inequality follows from the Hilbert-space inequality
in L². The Bochner scalar-vector version uses the integral norm inequality and the
scalar result, so its codomain need only be a real normed space.
-/

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem inner_toLp_eq_integral_mul {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp only [hfx, hgx, Real.inner_apply]

/-- Scalar integral Cauchy--Schwarz in squared form. -/
theorem sq_integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  simpa only [inner_toLp_eq_integral_mul, ← pow_two] using h

/-- Two L² vector fields have an integrable pointwise inner product. -/
theorem MemLp.integrable_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  exact Eventually.of_forall fun x => norm_inner_le_norm _ _

/-- Integral Cauchy--Schwarz for two actual L² vector fields. -/
theorem sq_integral_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, inner ℝ (f x) (g x) ∂μ) ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have heq {v w : α → F} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
      inner ℝ (hv.toLp v) (hw.toLp w) = ∫ x, inner ℝ (v x) (w x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  simpa only [heq, real_inner_self_eq_norm_sq, ← pow_two] using h

/-- Scalar-vector integral Cauchy--Schwarz in squared norm form. -/
theorem norm_integral_smul_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → ℝ} {g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x • g x ∂μ‖ ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have ht := norm_integral_le_integral_norm (μ := μ) (fun x => f x • g x)
  simp only [norm_smul] at ht
  have hs := sq_integral_mul_le hf.norm hg.norm
  simp only [Real.norm_eq_abs, sq_abs] at hs
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  simpa only [Real.norm_eq_abs] using hs
end MeasureTheory
