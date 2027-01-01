/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedComparisonCoefficient

/-!
# Continuous coefficient for the printed entropy-scale alternative

The explicit two-scale loss is inserted into the same weighted comparison
coefficient. The scalar-deficit parameter is nonnegative in this variant.
-/

noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The source-parameter coefficient after changing the printed entropy scale. -/
def structureComparisonPrintedConstant (n : ℕ) (A Y D α₀ α₁ : ℝ) : ℝ :=
  let L := kernelComparisonTimeScale n A * (α₀ - α₁) / (1 - α₀)
  structureComparisonConstant n A
    (Y + (n : ℝ) / 2 * Real.log ((1 + L) * (1 + 2 * A * L / n))) D α₀ α₁

/-- Positivity of the coefficient with the printed entropy scale. -/
theorem structureComparisonPrintedConstant_pos (n : ℕ) (A Y D α₀ α₁ : ℝ) :
    0 < structureComparisonPrintedConstant n A Y D α₀ α₁ :=
  structureComparisonConstant_pos _ _ _ _ _ _

/-- Continuous dependence also holds for the printed scale when the scalar
deficit is nonnegative and the weight exponents satisfy their source order. -/
theorem continuous_structureComparisonPrintedConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {A Y D α₀ α₁ : X → ℝ}
    (hA : Continuous A) (hY : Continuous Y) (hD : Continuous D)
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁)
    (hA0 : ∀ x, 0 ≤ A x) (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1) :
    Continuous (fun x ↦ structureComparisonPrintedConstant n
      (A x) (Y x) (D x) (α₀ x) (α₁ x)) := by
  let L := fun x ↦ kernelComparisonTimeScale n (A x) * (α₀ x - α₁ x) / (1 - α₀ x)
  have hL : Continuous L :=
    (((continuous_kernelComparisonTimeScale n).comp hA).mul (hα₀.sub hα₁)).div
      (continuous_const.sub hα₀) (fun x ↦ (sub_pos.mpr (hα₀1 x)).ne')
  have hL0 (x) : 0 ≤ L x :=
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _)
      (sub_pos.mpr (hα x))) (sub_pos.mpr (hα₀1 x))).le
  have hlog : Continuous (fun x ↦ Real.log ((1 + L x) * (1 + 2 * A x * L x / n))) := by
    apply Continuous.log (by fun_prop)
    intro x
    have hAx := hA0 x
    have hLx := hL0 x
    change (1 + L x) * (1 + 2 * A x * L x / n) ≠ 0
    positivity
  exact continuous_structureComparisonConstant hn hA
    (hY.add (continuous_const.mul hlog)) hD hα₀ hα₁ hα hα₀1

end RicciFlow.Bamler.Structure
