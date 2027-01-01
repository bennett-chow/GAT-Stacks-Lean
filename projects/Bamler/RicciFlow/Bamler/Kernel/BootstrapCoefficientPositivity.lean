/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.BootstrapConstants

/-! # Positivity of the literal bootstrap coefficient in every dimension -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The literal bootstrap coefficient is positive at nonnegative deficits in every dimension. -/
theorem kernelBound_pos_all_dimensions (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < kernelBound n κ := by
  cases n with
  | zero =>
    simp only [kernelBound, pow_zero, mul_one]
    exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (volumeFactor_pos 0 κ)
  | succ n => exact kernelBound_pos (Nat.succ_pos n) hκ

end RicciFlow.Bamler.HeatKernelBootstrap
