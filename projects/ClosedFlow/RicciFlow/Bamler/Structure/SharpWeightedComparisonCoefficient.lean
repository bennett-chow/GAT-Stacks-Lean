/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SharpKernelComparisonCoefficient

/-! # The entropy-independent coefficient for sharp weighted comparison -/

noncomputable section
namespace RicciFlow.Bamler.Structure

/-- The coefficient retains potential normalization and no entropy reference. -/
def weightedKernelComparisonSharpConstant (n : ℕ) (α₀ α₁ Rmin D L0 L1 : ℝ) : ℝ :=
  kernelPowerComparisonSharpConstant n ((1 - α₀) / (1 - α₁)) Rmin D L0 L1 ^ (1 - α₁) *
    Real.exp (|α₀| * ((n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L0))) +
      |α₁| * ((n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L1))))

/-- Positivity holds for all numerical inputs. -/
theorem weightedKernelComparisonSharpConstant_pos (n : ℕ) (α₀ α₁ Rmin D L0 L1 : ℝ) :
    0 < weightedKernelComparisonSharpConstant n α₀ α₁ Rmin D L0 L1 := by
  exact mul_pos (Real.rpow_pos_of_pos (kernelPowerComparisonSharpConstant_pos _ _ _ _ _ _) _)
    (Real.exp_pos _)

/-- Joint continuity on the full ordered exponent domain, including negative weights. -/
theorem continuous_weightedKernelComparisonSharpConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {α₀ α₁ R D L0 L1 : X → ℝ}
    (hα₀ : Continuous α₀) (hα₁ : Continuous α₁) (hR : Continuous R)
    (hD : Continuous D) (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hα : ∀ x, α₁ x < α₀ x) (hα₀1 : ∀ x, α₀ x < 1)
    (hL0₀ : ∀ x, 0 ≤ L0 x) (hL1₀ : ∀ x, 0 ≤ L1 x) :
    Continuous (fun x ↦ weightedKernelComparisonSharpConstant n (α₀ x) (α₁ x) (R x)
      (D x) (L0 x) (L1 x)) := by
  have hp (x) : 0 < 1 - α₁ x := sub_pos.mpr ((hα x).trans (hα₀1 x))
  have hl : Continuous (fun x ↦ (1 - α₀ x) / (1 - α₁ x)) :=
    (continuous_const.sub hα₀).div (continuous_const.sub hα₁) (fun x ↦ (hp x).ne')
  have hC := continuous_kernelPowerComparisonSharpConstant hn hl hR hD hL0 hL1
    (fun x ↦ div_pos (sub_pos.mpr (hα₀1 x)) (hp x))
    (fun x ↦ (div_lt_one (hp x)).mpr (sub_lt_sub_left (hα x) 1)) hL0₀
  have hB (L : X → ℝ) (hL : Continuous L) (hL₀ : ∀ x, 0 ≤ L x) :
      Continuous (fun x ↦ (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L x))) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.add hL)).log
      (fun x ↦ (mul_pos (by positivity : 0 < 4 * Real.pi)
        (add_pos_of_pos_of_nonneg zero_lt_one (hL₀ x))).ne'))
  exact (hC.rpow (continuous_const.sub hα₁)
    (fun x ↦ Or.inl (kernelPowerComparisonSharpConstant_pos n
      ((1 - α₀ x) / (1 - α₁ x)) (R x) (D x) (L0 x) (L1 x)).ne')).mul
      ((hα₀.abs.mul (hB L0 hL0 hL0₀)).add (hα₁.abs.mul (hB L1 hL1 hL1₀))).rexp

end RicciFlow.Bamler.Structure
