/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelComparisonCoefficient
import RicciFlow.Bamler.Structure.KernelComparisonConstants

/-!
# Continuous coefficients for weighted conjugate-measure comparison

The coefficients retain the potential normalization and the source's
time-gap ratio. Their continuity includes arbitrary signs of the weight
exponents on the domain `α₁ < α₀ < 1`.
-/

noncomputable section

namespace RicciFlow.Bamler.Structure

/-- Coefficient after passing from kernel powers to weighted measures. -/
def weightedKernelComparisonConstant (n : ℕ) (α₀ α₁ Rmin Y D L0 L1 : ℝ) : ℝ :=
  kernelPowerComparisonOrConstant n ((1 - α₀) / (1 - α₁)) Rmin Y D L0 L1 ^ (1 - α₁) *
    Real.exp (|α₀| * ((n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L0))) +
      |α₁| * ((n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L1))))

/-- Positivity of the weighted comparison coefficient. -/
theorem weightedKernelComparisonConstant_pos (n : ℕ) (α₀ α₁ Rmin Y D L0 L1 : ℝ) :
    0 < weightedKernelComparisonConstant n α₀ α₁ Rmin Y D L0 L1 :=
  mul_pos (Real.rpow_pos_of_pos (kernelPowerComparisonOrConstant_pos _ _ _ _ _ _ _) _)
    (Real.exp_pos _)

/-- Joint continuous dependence of the weighted-measure coefficient on its
admissible exponent and nonnegative time-budget parameters. -/
theorem continuous_weightedKernelComparisonConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {α₀ α₁ R Y D L0 L1 : X → ℝ}
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁) (hR : Continuous R) (hY : Continuous Y)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1)
    (hL0₀ : ∀ x, 0 ≤ L0 x) (hL1₀ : ∀ x, 0 ≤ L1 x) :
    Continuous (fun x ↦ weightedKernelComparisonConstant n (α₀ x) (α₁ x) (R x) (Y x)
      (D x) (L0 x) (L1 x)) := by
  have hp (x) : 0 < 1 - α₁ x := sub_pos.mpr ((hα x).trans (hα₀1 x))
  have hl : Continuous (fun x ↦ (1 - α₀ x) / (1 - α₁ x)) :=
    (continuous_const.sub hα₀).div (continuous_const.sub hα₁) (fun x ↦ (hp x).ne')
  have hC := continuous_kernelPowerComparisonOrConstant hn hl hR hY hD hL0 hL1
    (fun x ↦ div_pos (sub_pos.mpr (hα₀1 x)) (hp x))
    (fun x ↦ (div_lt_one (hp x)).mpr (sub_lt_sub_left (hα x) 1)) hL1₀
  have hB (L : X → ℝ) (hL : Continuous L) (hL₀ : ∀ x, 0 ≤ L x) :
      Continuous (fun x ↦ (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L x))) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add hL)).log
      (fun x ↦ (mul_pos (by positivity : 0 < 4 * Real.pi)
        (add_pos_of_pos_of_nonneg zero_lt_one (hL₀ x))).ne'))
  exact (hC.rpow (continuous_const.sub hα₁)
    (fun x ↦ Or.inl (kernelPowerComparisonOrConstant_pos n
      ((1 - α₀ x) / (1 - α₁ x)) (R x) (Y x) (D x) (L0 x) (L1 x)).ne')).mul
      ((hα₀.abs.mul (hB L0 hL0 hL0₀)).add (hα₁.abs.mul (hB L1 hL1 hL1₀))).rexp

/-- Coefficient with the source's time budgets inserted. -/
def structureComparisonConstant (n : ℕ) (A Y D α₀ α₁ : ℝ) : ℝ :=
  weightedKernelComparisonConstant n α₀ α₁ (-A) Y D (D ^ 2)
    (kernelComparisonTimeScale n A * (α₀ - α₁) / (1 - α₀))

/-- Positivity of the source-parameter comparison coefficient. -/
theorem structureComparisonConstant_pos (n : ℕ) (A Y D α₀ α₁ : ℝ) :
    0 < structureComparisonConstant n A Y D α₀ α₁ :=
  weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _

/-- The final source-parameter coefficient is continuous on the exponent domain. -/
theorem continuous_structureComparisonConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {A Y D α₀ α₁ : X → ℝ}
    (hA : Continuous A) (hY : Continuous Y) (hD : Continuous D)
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁)
    (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1) :
    Continuous (fun x ↦ structureComparisonConstant n (A x) (Y x) (D x) (α₀ x) (α₁ x)) := by
  apply continuous_weightedKernelComparisonConstant hn hα₀ hα₁ hA.neg hY hD
    (hD.pow 2) _ hα hα₀1 (fun x ↦ sq_nonneg (D x))
      (fun x ↦ (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _)
        (sub_pos.mpr (hα x))) (sub_pos.mpr (hα₀1 x))).le)
  exact (((continuous_kernelComparisonTimeScale n).comp hA).mul (hα₀.sub hα₁)).div
    (continuous_const.sub hα₀) (fun x ↦ (sub_pos.mpr (hα₀1 x)).ne')

end RicciFlow.Bamler.Structure
