/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelComparisonCoefficient

/-!
# Entropy-independent coefficient for sharp kernel comparison

The first-pole entropy remains in its exact exponential factor. The coefficient
retains the closed-center-ball upper weight and the ordered logarithmic loss.
-/

noncomputable section
open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.Structure

/-- Explicit coefficient after retaining the first-pole Nash reference. -/
def kernelPowerComparisonSharpConstant (n : ℕ) (l R D L0 L1 : ℝ) : ℝ :=
  let A := Real.sqrt ((n : ℝ) / 2 - R)
  let q0 := Real.sqrt (Hn n * L0)
  let U0 := A * (Real.sqrt (2 * (Hn n * L0)) + q0) +
    (n : ℝ) / 2 * Real.log (1 + L0)
  kernelPowerComparisonConstant n l R (A * (2 * q0 + D) + l * U0) D L0 L1


/-- The sharp coefficient is positive for every numerical input. -/
theorem kernelPowerComparisonSharpConstant_pos (n : ℕ) (l R D L0 L1 : ℝ) :
    0 < kernelPowerComparisonSharpConstant n l R D L0 L1
 := by
  exact kernelPowerComparisonConstant_pos _ _ _ _ _ _ _

/-- Joint continuity includes the zero first-pole time budget. -/
theorem continuous_kernelPowerComparisonSharpConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {l R D L0 L1 : X → ℝ}
    (hl : Continuous l) (hR : Continuous R) (hD : Continuous D)
    (hL0 : Continuous L0) (hL1 : Continuous L1)
    (hl0 : ∀ x, 0 < l x) (hl1 : ∀ x, l x < 1) (hL0₀ : ∀ x, 0 ≤ L0 x) :
    Continuous (fun x ↦ kernelPowerComparisonSharpConstant n (l x) (R x)
      (D x) (L0 x) (L1 x)) := by
  have hA : Continuous (fun x ↦ Real.sqrt ((n : ℝ) / 2 - R x)) := by fun_prop
  have hq : Continuous (fun x ↦ Real.sqrt (Hn n * L0 x)) := by fun_prop
  have hq2 : Continuous (fun x ↦ Real.sqrt (2 * (Hn n * L0 x))) := by fun_prop
  have hlog : Continuous (fun x ↦ Real.log (1 + L0 x)) :=
    (continuous_const.add hL0).log
      (fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hL0₀ x)).ne')
  apply continuous_kernelPowerComparisonConstant hn hl hR _ hD hL0 hL1 hl0 hl1
  exact (hA.mul ((continuous_const.mul hq).add hD)).add
    (hl.mul ((hA.mul (hq2.add hq)).add (continuous_const.mul hlog)))

end RicciFlow.Bamler.Structure
