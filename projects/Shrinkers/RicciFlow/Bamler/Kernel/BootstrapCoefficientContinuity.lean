/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashLogGradient

/-! # Continuity of the literal bootstrap coefficients in every dimension

At dimension zero the time-scale factor has exponent zero. The volume factor
is positive and continuous, so no continuity assumption about the auxiliary
time scale is needed. Existing numerical functions and positive-dimensional
results remain unchanged.
-/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The literal rank-zero coefficient is continuous on the entire real line. -/
theorem continuous_kernelBound_zero : Continuous (kernelBound 0) := by
  change Continuous (fun κ : ℝ => 2 * Real.exp κ /
    (volumeFactor 0 κ * timeScale 0 κ ^ 0))
  simp only [pow_zero, mul_one]
  exact (continuous_const.mul Real.continuous_exp).div (continuous_volumeFactor 0)
    (fun κ => (volumeFactor_pos 0 κ).ne')

/-- The literal coefficient is continuous on the nonnegative parameter domain in every dimension. -/
theorem continuousOn_kernelBound_all_dimensions (n : ℕ) :
    ContinuousOn (kernelBound n) (Ici 0) := by
  rcases n with _ | n
  · exact continuous_kernelBound_zero.continuousOn
  · exact continuousOn_kernelBound (Nat.succ_pos n)

/-- The existing logarithmic gradient coefficient is continuous in every dimension. -/
theorem continuous_logGradientKernelBound_all_dimensions (n : ℕ) :
    Continuous (logGradientKernelBound n) := by
  have hc : Continuous (fun u : ℝ => kernelBound n (max 0 (-u / 2))) :=
    (continuousOn_kernelBound_all_dimensions n).comp_continuous
      (continuous_const.max (continuous_id.neg.div_const 2))
      (fun u => le_max_left 0 (-u / 2))
  exact continuous_const.max ((continuous_const.mul hc).mul
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)))

end RicciFlow.Bamler.HeatKernelBootstrap
