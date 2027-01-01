/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHessianParameters

/-! # Uniform numerical parameters for the unweighted radial pairing

These coefficients collect the actual Poincare and moment reductions.
Their geometric application is a separate proof; no geometric estimate is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- Prospective radius-normalized pairing error, retaining the actual
Hessian, gradient, Gram and mean coefficients. -/
def almostRadialPairingError (n : ℕ) (ε δ : ℝ) : ℝ :=
  let B := Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹
  let C := (32 * ((n : ℝ) / 2 + δ / ε) + 192 * (n : ℝ) ^ 2) / ε ^ 2
  Real.sqrt (Real.pi / ε) *
    (Real.sqrt (almostRadialHessianError n ε δ) * Real.sqrt (2 / ε) +
      Real.sqrt (2 * δ / ε) * Real.sqrt C +
      2 * (n : ℝ) * Real.sqrt (B / ε) * Real.sqrt (2 / ε)) +
    4 * Real.sqrt (2 * (n : ℝ) * δ) / ε ^ 2 +
    4 * (n : ℝ) * Real.sqrt (B / ε) / ε

/-- For fixed dimension and band, the numerical error tends to zero. -/
theorem tendsto_almostRadialPairingError_zero (n : ℕ) (ε : ℝ) :
    Tendsto (almostRadialPairingError n ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialPairingError n ε) := by
    unfold almostRadialPairingError almostRadialHessianError
    fun_prop
  simpa only [almostRadialPairingError, almostRadialHessianError,
    mul_zero, zero_div, Real.sqrt_zero, zero_mul, add_zero] using hc.tendsto (0 : ℝ)

private theorem exists_radial_pairing_threshold (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ min (weakSplittingDimensionThreshold n) ((min ε (16 : ℝ)⁻¹) ^ 2 / 32) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialPairingError n ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold n) ((min ε (16 : ℝ)⁻¹) ^ 2 / 32)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec n).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialPairingError n ε δ < ε :=
    (tendsto_almostRadialPairingError_zero n ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A positive dimension/band-only threshold chosen before the geometry. -/
def almostRadialPairingThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_pairing_threshold n h) else 0

/-- The threshold enforces the common moment caps and small numerical error. -/
theorem almostRadialPairingThreshold_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialPairingThreshold n ε ∧
      almostRadialPairingThreshold n ε ≤ weakSplittingDimensionThreshold n ∧
      almostRadialPairingThreshold n ε ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 32 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialPairingThreshold n ε),
        almostRadialPairingError n ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_radial_pairing_threshold n hε)
  simp only [almostRadialPairingThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
