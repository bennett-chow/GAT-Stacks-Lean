/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # A triangular projected box in the actual time/two-level measure -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.MeasureTheory

/-- A centered triangular spatial box, represented directly in the two
ordinary real level coordinates used by successive scalar coarea. -/
def triangularLevelBox (a₀₀ a₁₀ a₁₁ c₀ c₁ R C : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (c₀ - C * R / a₀₀) (c₀ + C * R / a₀₀) ∧
    z.2 ∈ Icc (c₁ - a₁₀ * (z.1 - c₀) / a₁₁ - C * R / a₁₁)
      (c₁ - a₁₀ * (z.1 - c₀) / a₁₁ + C * R / a₁₁)}

/-- Shearing the second interval does not change its product area. -/
theorem volume_triangularLevelBox
    (a₀₀ a₁₀ a₁₁ c₀ c₁ R C : ℝ) (ha₀₀ : 0 < a₀₀) (ha₁₁ : 0 < a₁₁)
    (hR : 0 ≤ R) (hC : 0 ≤ C) :
    (volume.prod volume) (triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C) =
      ENNReal.ofReal (4 * C ^ 2 * R ^ 2 / (a₀₀ * a₁₁)) := by
  let J := Icc (c₀ - C * R / a₀₀) (c₀ + C * R / a₀₀)
  have hbox : MeasurableSet (triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C) := by
    apply MeasurableSet.inter
    · exact measurable_fst measurableSet_Icc
    · exact (isClosed_le (by fun_prop) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (by fun_prop)).measurableSet
  rw [Measure.prod_apply hbox]
  have hsection (u : ℝ) :
      volume {v : ℝ | (u, v) ∈ triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C} =
      J.indicator (fun _ => ENNReal.ofReal (2 * C * R / a₁₁)) u := by
    by_cases hu : u ∈ J
    · have hs : {v : ℝ | (u, v) ∈ triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C} =
        Icc (c₁ - a₁₀ * (u - c₀) / a₁₁ - C * R / a₁₁)
          (c₁ - a₁₀ * (u - c₀) / a₁₁ + C * R / a₁₁) := by
        ext v
        simp only [triangularLevelBox, mem_ofPred_eq, hu, true_and, J] at *
      rw [hs, Real.volume_Icc, Set.indicator_of_mem hu]
      congr 1
      ring
    · have hs : {v : ℝ | (u, v) ∈ triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C} = ∅ := by
        ext v
        simp only [triangularLevelBox, mem_ofPred_eq, hu, false_and, mem_empty_iff_false, J] at *
      rw [hs, measure_empty, Set.indicator_of_notMem hu]
  change (∫⁻ u : ℝ, volume {v : ℝ | (u, v) ∈
    triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C}) = _
  simp_rw [hsection]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  have heq : (c₀ + C * R / a₀₀) - (c₀ - C * R / a₀₀) = 2 * C * R / a₀₀ := by ring
  rw [heq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [ha₀₀.ne', ha₁₁.ne']
  ring

/-- The actual parameter measure of a radius-five parabolic projected box
is the expected fourth power divided by the triangular determinant. -/
theorem volume_parabolic_triangularLevelBox
    (a₀₀ a₁₀ a₁₁ c₀ c₁ t R C : ℝ) (ha₀₀ : 0 < a₀₀) (ha₁₁ : 0 < a₁₁)
    (hR : 0 ≤ R) (hC : 0 ≤ C) :
    (volume.prod (volume.prod volume))
      (Icc (t - 25 * R ^ 2) (t + 25 * R ^ 2) ×ˢ
        triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C) =
      ENNReal.ofReal (200 * C ^ 2 * R ^ 4 / (a₀₀ * a₁₁)) := by
  rw [Measure.prod_prod, Real.volume_Icc,
    volume_triangularLevelBox a₀₀ a₁₀ a₁₁ c₀ c₁ R C ha₀₀ ha₁₁ hR hC,
    ← ENNReal.ofReal_mul (by nlinarith only [sq_nonneg R])]
  congr 1
  ring
end RicciFlow.MeasureTheory
