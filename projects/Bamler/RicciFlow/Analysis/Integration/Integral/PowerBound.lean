/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact integral bounds from an integrable real power

Domination by A times a shifted power yields genuine integrability and the
unchanged coefficient A/(α+1). The exponent may be negative, provided α>-1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral

/-- An actual measurable signed function dominated by an integrable shifted
power is integrable, with the exact integrated coefficient. -/
theorem integrableOn_and_abs_integral_le_of_power_bound
    {f : ℝ → ℝ} {a b α A : ℝ} (hab : a ≤ b) (hα : -1 < α)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hbound : ∀ r ∈ Ioo a b, |f r| ≤ A * (r - a) ^ α) :
    IntegrableOn f (Ioo a b) ∧
      |∫ r in Ioo a b, f r| ≤ A / (α + 1) * (b - a) ^ (α + 1) := by
  have hp : IntervalIntegrable (fun r : ℝ => (r - a) ^ α) volume a b := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b := b - a)).comp_sub_right a
  have hdom : IntegrableOn (fun r : ℝ => A * (r - a) ^ α) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hp.const_mul A)
  have hb : ∀ᵐ r ∂volume.restrict (Ioo a b), ‖f r‖ ≤ A * (r - a) ^ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hbound r hr
  refine ⟨hdom.mono' hf hb, ?_⟩
  have he : (∫ r in Ioo a b, A * (r - a) ^ α) = A / (α + 1) * (b - a) ^ (α + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun r : ℝ => r ^ α) a,
      sub_self, integral_rpow (Or.inl hα),
      Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
    ring
  exact (norm_integral_le_of_norm_le hdom hb).trans_eq he

end RicciFlow.Analysis.Integration.Integral
