/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyLipschitz
import Mathlib.Analysis.Normed.MulAction

/-! Cheeger energy is exactly homogeneous of degree two under real scalar
multiplication on the actual L2 space. The proof treats the zero scalar and
infinite energies explicitly and uses the general Lipschitz composition bound. -/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] in
private theorem compLp_smul_eq {μ : Measure X} (c : ℝ) (u : Lp ℝ 2 μ) :
    (lipschitzWith_smul c : LipschitzWith ‖c‖₊ (fun x : ℝ => c • x)).compLp
      (smul_zero c) u = c • u := by
  apply Lp.ext
  filter_upwards [(lipschitzWith_smul c : LipschitzWith ‖c‖₊ (fun x : ℝ => c • x)).coeFn_compLp
    (smul_zero c) u, Lp.coeFn_smul c u] with x hx hy
  exact hx.trans hy.symm

theorem cheegerEnergy_smul_le {μ : Measure X} (c : ℝ) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ (c • u) ≤ (‖c‖₊ : ℝ≥0∞) ^ 2 * cheegerEnergy μ u := by
  have h := cheegerEnergy_compLp_le_mul
    (lipschitzWith_smul c : LipschitzWith ‖c‖₊ (fun x : ℝ => c • x)) (smul_zero c) u
  rwa [compLp_smul_eq] at h

theorem cheegerEnergy_smul {μ : Measure X} (c : ℝ) (u : Lp ℝ 2 μ) :
    cheegerEnergy μ (c • u) = (‖c‖₊ : ℝ≥0∞) ^ 2 * cheegerEnergy μ u := by
  by_cases hc : c = 0
  · subst c
    simp
  · apply le_antisymm (cheegerEnergy_smul_le c u)
    have h := cheegerEnergy_smul_le c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc] at h
    have hconst : (‖c‖₊ : ℝ≥0∞) ^ 2 * (‖c⁻¹‖₊ : ℝ≥0∞) ^ 2 = 1 := by
      rw [← mul_pow, ← ENNReal.coe_mul, ← nnnorm_mul, mul_inv_cancel₀ hc]
      simp
    calc
      _ ≤ (‖c‖₊ : ℝ≥0∞) ^ 2 *
          ((‖c⁻¹‖₊ : ℝ≥0∞) ^ 2 * cheegerEnergy μ (c • u)) := by gcongr
      _ = _ := by rw [← mul_assoc, hconst, one_mul]
end MeasureTheory
