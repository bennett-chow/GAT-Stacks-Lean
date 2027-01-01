/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Uniform error envelope for Gaussian tensor transfer

The bounded source energies are separated from three vanishing energies.
This scalar envelope is used with the actual geometric transfer theorem;
it does not assert that a KRF source supplies these hypotheses.
-/

noncomputable section
open Filter
open scoped Topology
namespace AnalyticMMP.TerminalMetric
/-- Source-independent envelope for the Gaussian terminal-tensor transfer errors. -/
def gaussianTransferError (d C₀ C₁ A W P Q M H E Ec : ℝ) : ℝ :=
  2 * (C₀ * (1 + d) * H +
    (1 / 2 : ℝ) * Real.sqrt Q * Real.sqrt (4 * A ^ 2 * H) +
    Real.sqrt (d * H) * Real.sqrt (A ^ 2 * Q) +
    Real.sqrt M * Real.sqrt (2 * C₀ ^ 2 * A ^ 2 * (1 + d) * H)) +
  Real.sqrt P * Real.sqrt (3 * A ^ 2 * C₀ ^ 2 * E + C₀ ^ 2 * Ec) +
  (C₀ + W * C₁ / 2) * Real.sqrt 6 * Real.sqrt E

/-- The envelope vanishes when its three small source energies vanish. -/
theorem tendsto_gaussianTransferError_zero
    {J : Type*} {l : Filter J} (d C₀ C₁ A W P Q M : ℝ)
    {H E Ec : J → ℝ} (hH : Tendsto H l (𝓝 0)) (hE : Tendsto E l (𝓝 0))
    (hc : Tendsto Ec l (𝓝 0)) :
    Tendsto (fun i => gaussianTransferError d C₀ C₁ A W P Q M (H i) (E i) (Ec i))
      l (𝓝 0) := by
  unfold gaussianTransferError
  have h1 := hH.const_mul (C₀ * (1 + d))
  have h2 := (hH.const_mul (4 * A ^ 2)).sqrt.const_mul ((1 / 2 : ℝ) * Real.sqrt Q)
  have h3 := (hH.const_mul d).sqrt.mul_const (Real.sqrt (A ^ 2 * Q))
  have h4 := (hH.const_mul (2 * C₀ ^ 2 * A ^ 2 * (1 + d))).sqrt.const_mul (Real.sqrt M)
  have h5 := ((hE.const_mul (3 * A ^ 2 * C₀ ^ 2)).add
    (hc.const_mul (C₀ ^ 2))).sqrt.const_mul (Real.sqrt P)
  have h6 := hE.sqrt.const_mul ((C₀ + W * C₁ / 2) * Real.sqrt 6)
  simpa only [mul_zero, zero_add, add_zero, Real.sqrt_zero, zero_mul] using
    (((h1.add h2).add h3).add h4).const_mul 2 |>.add h5 |>.add h6

/-- Uniform energy bounds and total L2 calibration control the explicit transfer error. -/
theorem gaussian_transfer_bound_le_error
    {d C₀ C₁ A W P Q M H E Ec p q m e₀ e₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hW : 0 ≤ W)
    (hp : p ≤ P) (hq : q ≤ Q) (hm : m ≤ M)
    (he₀ : e₀ ≤ e₁) (he₁ : e₁ ≤ Real.sqrt 6 * Real.sqrt E) :
    C₀ * e₀ + 2 * (C₀ * (1 + d) * H +
      (1 / 2 : ℝ) * Real.sqrt q * Real.sqrt (4 * A ^ 2 * H) +
      Real.sqrt (d * H) * Real.sqrt (A ^ 2 * q) +
      Real.sqrt m * Real.sqrt (2 * C₀ ^ 2 * A ^ 2 * (1 + d) * H)) +
      (Real.sqrt p * Real.sqrt (3 * A ^ 2 * C₀ ^ 2 * E + C₀ ^ 2 * Ec) +
        W * C₁ / 2 * e₁) ≤ gaussianTransferError d C₀ C₁ A W P Q M H E Ec := by
  have hq1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (Real.sqrt_nonneg (4 * A ^ 2 * H))
  have hq2 := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq (sq_nonneg A)))
    (Real.sqrt_nonneg (d * H))
  have hm1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm)
    (Real.sqrt_nonneg (2 * C₀ ^ 2 * A ^ 2 * (1 + d) * H))
  have hp1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp)
    (Real.sqrt_nonneg (3 * A ^ 2 * C₀ ^ 2 * E + C₀ ^ 2 * Ec))
  have hb := mul_le_mul_of_nonneg_left (he₀.trans he₁) hC₀
  have he := mul_le_mul_of_nonneg_left he₁
    (div_nonneg (mul_nonneg hW hC₁) (by norm_num : (0 : ℝ) ≤ 2))
  unfold gaussianTransferError
  nlinarith
end AnalyticMMP.TerminalMetric
