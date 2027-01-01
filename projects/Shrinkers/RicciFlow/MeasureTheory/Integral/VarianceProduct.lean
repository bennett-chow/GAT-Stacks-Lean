/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! # Variance decomposition and tensorization on product probability spaces -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace MeasureTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

section Mean
variable [SFinite μ] [IsProbabilityMeasure ν]

private theorem memLp_two_slice_ae {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

private theorem sq_integral_le_integral_sq {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} [IsProbabilityMeasure ρ] {f : γ → ℝ} (hf : MemLp f 2 ρ) :
    (∫ x, f x ∂ρ) ^ 2 ≤ ∫ x, f x ^ 2 ∂ρ := by
  have h := variance_nonneg f ρ
  rw [variance_eq_sub hf] at h
  simp only [Pi.pow_apply] at h
  linarith only [h]

/-- Averaging the second factor against a probability measure preserves L2. -/
theorem MemLp.integral_prod_right_two {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x, y) ∂ν) 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.integral_prod_right').mpr
  apply hf.integrable_sq.integral_prod_left.mono'
    (hf.aestronglyMeasurable.integral_prod_right'.pow 2)
  filter_upwards [memLp_two_slice_ae hf] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_integral_sq hx

/-- Averaging the second factor contracts the actual square integral. -/
theorem integral_sq_integral_prod_right_le {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    (∫ x, (∫ y, f (x, y) ∂ν) ^ 2 ∂μ) ≤ ∫ p, f p ^ 2 ∂μ.prod ν := by
  rw [integral_prod _ hf.integrable_sq]
  exact integral_mono_ae hf.integral_prod_right_two.integrable_sq
    hf.integrable_sq.integral_prod_left ((memLp_two_slice_ae hf).mono fun x hx =>
      sq_integral_le_integral_sq hx)

end Mean

section Variance
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The law of total variance for an actual product probability measure. -/
theorem variance_prod_eq_integral_variance_add {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    variance f (μ.prod ν) =
      (∫ x, variance (fun y => f (x, y)) ν ∂μ) +
        variance (fun x => ∫ y, f (x, y) ∂ν) μ := by
  have hvar : (∫ x, variance (fun y => f (x, y)) ν ∂μ) =
      (∫ p, f p ^ 2 ∂μ.prod ν) - ∫ x, (∫ y, f (x, y) ∂ν) ^ 2 ∂μ := by
    calc
      _ = ∫ x, ((∫ y, f (x, y) ^ 2 ∂ν) - (∫ y, f (x, y) ∂ν) ^ 2) ∂μ :=
        integral_congr_ae ((memLp_two_slice_ae hf).mono fun x hx => variance_eq_sub hx)
      _ = _ := by
        rw [integral_sub hf.integrable_sq.integral_prod_left
          hf.integral_prod_right_two.integrable_sq, ← integral_prod _ hf.integrable_sq]
  rw [hvar, variance_eq_sub hf, variance_eq_sub hf.integral_prod_right_two,
    ← integral_prod _ (hf.integrable (by norm_num))]
  simp only [Pi.pow_apply]
  ring

/-- The variances of the second-factor slices form an integrable function. -/
theorem integrable_variance_prod_right {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    Integrable (fun x => variance (fun y => f (x, y)) ν) μ := by
  apply (hf.integrable_sq.integral_prod_left.sub hf.integral_prod_right_two.integrable_sq).congr
  filter_upwards [memLp_two_slice_ae hf] with x hx
  exact (variance_eq_sub hx).symm

/-- Variance of the second-factor average is bounded by the average slice variance. -/
theorem variance_integral_prod_right_le_integral_variance {f : α × β → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) :
    variance (fun x => ∫ y, f (x, y) ∂ν) μ ≤
      ∫ y, variance (fun x => f (x, y)) μ ∂ν := by
  let a (x : α) := ∫ y, f (x, y) ∂ν
  let b (y : β) := ∫ x, f (x, y) ∂μ
  have hswap : MemLp (fun q : β × α => f (q.2, q.1)) 2 (ν.prod μ) :=
    hf.comp_measurePreserving Measure.measurePreserving_swap
  have hb : MemLp b 2 ν := hswap.integral_prod_right_two
  let g (q : α × β) := f q - b q.2
  have hg : MemLp g 2 (μ.prod ν) := hf.sub (hb.comp_snd μ)
  have hint : Integrable f (μ.prod ν) := hf.integrable (by norm_num)
  have hab : (∫ y, b y ∂ν) = ∫ x, a x ∂μ := by
    rw [← integral_prod_symm f hint, integral_prod f hint]
  have hm : (fun x => ∫ y, g (x, y) ∂ν) =ᵐ[μ]
      (fun x => a x - ∫ z, a z ∂μ) := by
    filter_upwards [hint.prod_right_ae] with x hx
    dsimp only [g]
    rw [integral_sub hx (hb.integrable (by norm_num)), hab]
  have hl : (∫ x, (∫ y, g (x, y) ∂ν) ^ 2 ∂μ) = variance a μ := by
    rw [variance_eq_integral hf.integral_prod_right_two.aemeasurable]
    exact integral_congr_ae (hm.fun_comp (fun z : ℝ => z ^ 2))
  have hr : (∫ q, g q ^ 2 ∂μ.prod ν) =
      ∫ y, variance (fun x => f (x, y)) μ ∂ν := by
    rw [integral_prod_symm _ hg.integrable_sq]
    apply integral_congr_ae
    filter_upwards [hf.aestronglyMeasurable.prodMk_right] with y hy
    exact (variance_eq_integral hy.aemeasurable).symm
  have hh := integral_sq_integral_prod_right_le hg
  rwa [hl, hr] at hh

/-- Two-factor variance tensorization with coefficient one for an arbitrary L2 function. -/
theorem variance_prod_le_integral_variance_add {f : α × β → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) :
    variance f (μ.prod ν) ≤
      (∫ x, variance (fun y => f (x, y)) ν ∂μ) +
        ∫ y, variance (fun x => f (x, y)) μ ∂ν := by
  rw [variance_prod_eq_integral_variance_add hf]
  exact add_le_add le_rfl (variance_integral_prod_right_le_integral_variance hf)

end Variance

end MeasureTheory
