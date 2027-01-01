/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! # Finite-family mean and centered-error decomposition -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace MeasureTheory
/-- Split absolute error from constant references into centered error and error of the means. -/
theorem finset_integral_abs_sub_le_centered_add {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (J : Finset ι) (f : ι → X → ℝ)
    (c : ι → ℝ) (hf : ∀ i ∈ J, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ J, |f i x - c i| ∂μ) ≤
      (∫ x, ∑ i ∈ J, |f i x - ∫ y, f i y ∂μ| ∂μ) +
        ∑ i ∈ J, |(∫ y, f i y ∂μ) - c i| := by
  have hcenter (i) (hi : i ∈ J) :
      Integrable (fun x => |f i x - ∫ y, f i y ∂μ|) μ :=
    ((hf i hi).sub (integrable_const _)).abs
  calc
    _ ≤ ∫ x, (∑ i ∈ J, |f i x - ∫ y, f i y ∂μ|) +
        ∑ i ∈ J, |(∫ y, f i y ∂μ) - c i| ∂μ := by
      apply integral_mono
        (integrable_finsetSum _ (fun i hi => ((hf i hi).sub (integrable_const _)).abs))
        ((integrable_finsetSum _ hcenter).add (integrable_const _))
      intro x
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => abs_sub_le _ _ _)
    _ = _ := by
      rw [integral_add (integrable_finsetSum _ hcenter) (integrable_const _), integral_const]
      simp
end MeasureTheory
