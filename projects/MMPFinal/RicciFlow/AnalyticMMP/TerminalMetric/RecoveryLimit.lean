/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The coefficient-one limit in terminal length recovery

This is the scalar last step after all source and density-floor limits.
It proves no existence of a KRF calibration or a trajectory family.
-/

noncomputable section

namespace AnalyticMMP.TerminalMetric

open Filter
/-- With longitudinal displacement equal to transverse radius squared, the
terminal recovery error tends to zero. -/
theorem terminalRecoveryBound_tendsto (c₀ c₁ c₂ A : ℝ) :
    Tendsto (fun R : ℝ =>
      Real.sqrt (1 + c₀ / R ^ 2 + c₁ / R ^ 2) +
        c₂ * (1 + A + R) / R ^ 2) atTop (nhds 1) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hi2 := hi.pow 2
  have hc : Tendsto (fun R : ℝ =>
      Real.sqrt (1 + c₀ * (R⁻¹) ^ 2 + c₁ * (R⁻¹) ^ 2) +
        c₂ * ((1 + A) * (R⁻¹) ^ 2 + R⁻¹)) atTop (nhds 1) := by
    convert ((tendsto_const_nhds.add (hi2.const_mul c₀)).add
      (hi2.const_mul c₁)).sqrt.add
      (((hi2.const_mul (1 + A)).add hi).const_mul c₂) using 1
    simp
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hn : R ≠ 0 := ne_of_gt hR
  congr 1
  · congr 1
    simp only [div_eq_mul_inv, inv_pow]
  · field_simp

/-- Uniform two-parameter recovery bounds force the sharp coefficient one. -/
theorem le_one_of_terminalRecoveryBounds {v c₀ c₁ c₂ A : ℝ}
    (h : ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 1 ≤ R →
      v ≤ Real.sqrt (1 + c₀ / L + c₁ / R ^ 2) + c₂ * (1 + A + R) / L) :
    v ≤ 1 := by
  apply ge_of_tendsto (terminalRecoveryBound_tendsto c₀ c₁ c₂ A)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact h (R ^ 2) (by nlinarith) R hR

end AnalyticMMP.TerminalMetric

