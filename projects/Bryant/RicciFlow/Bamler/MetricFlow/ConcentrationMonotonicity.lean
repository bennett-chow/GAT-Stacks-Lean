/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration

/-! # Monotonicity in the concentration constant -/
set_option autoImplicit false
open scoped NNReal
namespace Bamler.MetricFlow
universe u

/-- Increasing the nonnegative concentration constant preserves the same metric flow. -/
theorem IsHConcentrated.mono {I : Set ℝ} {F : MetricFlow.{u} I}
    {H₀ H₁ : ℝ≥0} (hF : F.IsHConcentrated H₀) (hH : H₀ ≤ H₁) :
    F.IsHConcentrated H₁ := by
  intro s t hst x y
  exact (hF s t hst x y).trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hst))))

end Bamler.MetricFlow
