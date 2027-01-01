/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Exact positive dilation of nonnegative interval integrals. -/
open Set MeasureTheory
open scoped ENNReal

/-- Positive scaling of a nonnegative interval integral, including divergent integrals. -/
theorem Real.setLIntegral_comp_mul_Icc (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    ENNReal.ofReal s * (∫⁻ t in Icc a b, f (s * t)) =
      ∫⁻ t in Icc (s * a) (s * b), f t := by
  have hm : ENNReal.ofReal s • Measure.map (s * ·) volume = (volume : Measure ℝ) := by
    simpa only [abs_of_pos hs] using Real.smul_map_volume_mul_left hs.ne'
  have hpre : (fun t : ℝ => s * t) ⁻¹' Icc (s * a) (s * b) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc, mul_le_mul_iff_right₀ hs]
  conv_rhs => rw [← hm]
  rw [Measure.restrict_smul, lintegral_smul_measure]
  change _ = ENNReal.ofReal s * _
  rw [setLIntegral_map measurableSet_Icc hf (measurable_const_mul s), hpre]

/-- Reflection exchanges the two half intervals with no Jacobian factor. -/
theorem Real.setLIntegral_one_sub_half (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in Icc (0 : ℝ) (1 / 2), f t) =
      ∫⁻ t in Icc (1 / 2 : ℝ) 1, f (1 - t) := by
  have hm : Measure.map (fun t : ℝ => 1 - t) volume = (volume : Measure ℝ) :=
    volume.measurePreserving_sub_left 1 |>.map_eq
  have hpre : (fun t : ℝ => 1 - t) ⁻¹' Icc (0 : ℝ) (1 / 2) = Icc (1 / 2 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  conv_lhs => rw [← hm]
  rw [setLIntegral_map measurableSet_Icc hf (measurable_const_sub (1 : ℝ)), hpre]
