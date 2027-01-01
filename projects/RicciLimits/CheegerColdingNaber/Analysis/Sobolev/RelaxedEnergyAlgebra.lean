/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergy
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeAlgebra

/-! Scalar homogeneity of the extended relaxed quadratic energy. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Zero has zero relaxed energy, even for an infinite measure. -/
@[simp] theorem relaxedSlopeEnergy_zero (μ : Measure X) : relaxedSlopeEnergy μ 0 = 0 := by
  rw [(isMinimalRelaxedSlope_zero μ).energy_eq]
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]

/-- The extended energy is homogeneous of degree two, including zero scalars
and functions of infinite energy. -/
theorem relaxedSlopeEnergy_smul (μ : Measure X) (f : Lp ℝ 2 μ) (c : ℝ) :
    relaxedSlopeEnergy μ (c • f) = ENNReal.ofReal (c ^ 2) * relaxedSlopeEnergy μ f := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, relaxedSlopeEnergy_zero, zero_pow (by norm_num : 2 ≠ 0),
      ENNReal.ofReal_zero, zero_mul]
  by_cases hf : f ∈ relaxedSlopeDomain μ
  · have hg := isMinimalRelaxedSlope_minimalRelaxedSlope μ ⟨f, hf⟩
    rw [(hg.smul c).energy_eq, hg.energy_eq]
    rw [norm_smul, Real.norm_eq_abs, abs_abs, mul_pow, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg c)]
  · have hcf : c • f ∉ relaxedSlopeDomain μ := by
      rintro ⟨v, hv⟩
      apply hf
      refine ⟨|c⁻¹| • v, ?_⟩
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hv.smul c⁻¹
    rw [relaxedSlopeEnergy_eq_top_of_not_mem hf, relaxedSlopeEnergy_eq_top_of_not_mem hcf]
    exact (ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hc)))).symm

/-- Negation preserves the extended relaxed energy. -/
@[simp] theorem relaxedSlopeEnergy_neg (μ : Measure X) (f : Lp ℝ 2 μ) :
    relaxedSlopeEnergy μ (-f) = relaxedSlopeEnergy μ f := by
  simpa only [neg_one_smul, neg_sq, one_pow, ENNReal.ofReal_one, one_mul] using
    relaxedSlopeEnergy_smul μ f (-1)
end MeasureTheory
