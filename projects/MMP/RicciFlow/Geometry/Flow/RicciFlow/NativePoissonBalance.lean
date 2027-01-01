/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonSteps

/-! # Poisson targets in reference probability units -/
noncomputable section
open scoped Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Normalize by the total reference volume. The target L F
and initial density A must have equal mass in the unscaled
volume used in the Poisson compatibility equation. -/
def nativePoissonBalanceContract : Prop :=
  ∀ {M : Type*} [MeasurableSpace M] (ν : Measure M) [IsFiniteMeasure ν],
    ν univ ≠ 0 →
    let μ := (ν univ)⁻¹ • ν
    IsProbabilityMeasure μ ∧
    ∀ (A F : M → ℝ) (L : ℝ), L = (∫ x, A x ∂μ) → (∫ x, F x ∂μ) = 1 →
      (∫ x, L * F x ∂ν) = ∫ x, A x ∂ν

/-- Undo the same probability scaling on both sides of the
compatibility equation. No individual bound on F is used. -/
theorem native_poisson_balance : nativePoissonBalanceContract := by
  intro M _ ν _ hvol μ
  refine ⟨⟨ENNReal.inv_mul_cancel hvol (measure_ne_top _ _)⟩, ?_⟩
  intro A F L hL hF
  have h : (∫ x, L * F x ∂μ) = ∫ x, A x ∂μ := by
    rw [integral_const_mul, hF, mul_one, hL]
  unfold μ at h
  rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul] at h
  have hn : ((ν univ)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_pos hvol (measure_ne_top _ _)).ne'
  exact mul_left_cancel₀ hn h

end DifferentialGeometry.PDE.RicciFlow
end
