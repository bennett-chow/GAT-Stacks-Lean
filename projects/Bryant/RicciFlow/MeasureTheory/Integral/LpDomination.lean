/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-! # L2 errors transferred to a dominated probability measure

A finite density bound converts a volume L2 error to a weighted L1 error.
The finite seminorm hypothesis itself guarantees measurability.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory

/-- A finite dominating density transfers an L2 error to a probability L1 error. -/
lemma integral_norm_le_of_eLpNorm_two_le
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ ≤ c • ν) {f : X → ℝ}
    {η : ℝ} (hη : 0 ≤ η)
    (hbound : eLpNorm f 2 ν ≤ ENNReal.ofReal η) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ (c ^ ((1 : ℝ)/2)).toReal * η := by
  have hf : MemLp f 2 ν := hbound.trans_lt ENNReal.ofReal_lt_top
  have hm : AEStronglyMeasurable f μ :=
    hf.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul hμ)
  have h2 : eLpNorm f 2 μ ≤ c ^ ((1 : ℝ)/2) * ENNReal.ofReal η := by
    have h := eLpNorm_le_of_measure_le_smul (f := f) (p := 2) hμ
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
    change eLpNorm f 2 μ ≤ c ^ ((2 : ℝ)⁻¹) * eLpNorm f 2 ν at h
    simpa only [one_div] using h.trans (mul_le_mul_right hbound _)
  have hcf : c ^ ((1 : ℝ)/2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hfin : c ^ ((1 : ℝ)/2) * ENNReal.ofReal η ≠ ⊤ := ENNReal.mul_ne_top hcf ENNReal.ofReal_ne_top
  have h1 : eLpNorm f 1 μ ≤ c ^ ((1 : ℝ)/2) * ENNReal.ofReal η :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans h2
  refine ⟨memLp_one_iff_integrable.mp (h1.trans_lt (lt_top_iff_ne_top.mpr hfin)), ?_⟩
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
  have ht := ENNReal.toReal_mono hfin h1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] using ht

end MeasureTheory
