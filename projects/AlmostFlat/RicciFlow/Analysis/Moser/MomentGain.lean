/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration
/-!
# Uniform bounds from a quartic-cost moment gain

This measure-theoretic adapter uses the pinned general Moser iteration and
continuous Lp-limit theorems. The exponent gain is any real number greater
than one. The exact exponential constant comes from summing the logarithmic
iteration cost; no integer or parabolic dimension is introduced.

The moment-gain hypothesis remains explicit. Geometric weighted estimates
must produce it before this theorem supplies a pointwise bound.
-/
noncomputable section
open Filter MeasureTheory
namespace DifferentialGeometry.Analysis.Moser
open Parabolic.Moser Integration

private theorem quartic_factor {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (k : ℕ) :
    (C * κ ^ (4 * k)) ^ (1 / (2 * κ ^ k)) =
      Real.exp (moserIterationCost κ⁻¹ (Real.log C / 2) (2 * Real.log κ) k) := by
  rw [Real.rpow_def_of_pos (mul_pos hC (pow_pos hκ _)),
    Real.log_mul hC.ne' (pow_ne_zero _ hκ.ne'), Real.log_pow]
  congr 1
  simp only [moserIterationCost, Nat.cast_mul, Nat.cast_ofNat, inv_pow]
  field_simp
  ring

private theorem root_gain {L L' C κ : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hC : 0 < C) (hκ : 0 < κ) (k : ℕ)
    (hs : L' ^ (1 / κ) ≤ (C * κ ^ (4 * k)) * L) :
    L' ^ (1 / (2 * κ ^ (k + 1))) ≤
      Real.exp (moserIterationCost κ⁻¹ (Real.log C / 2) (2 * Real.log κ) k) *
        L ^ (1 / (2 * κ ^ k)) := by
  have hpow : 0 ≤ 1 / (2 * κ ^ k) := by positivity
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hL' _) hs hpow
  rw [← Real.rpow_mul hL', Real.mul_rpow (by positivity) hL, quartic_factor hC hκ k] at h
  have he : (1 / κ) * (1 / (2 * κ ^ k)) = 1 / (2 * κ ^ (k + 1)) := by
    rw [pow_succ]
    field_simp
  rwa [he] at h

/-- A continuous nonnegative function with a quartic-cost moment gain is bounded
pointwise by an explicit constant times its actual L2 norm. The measure need
not be normalized, but every nonempty open set must have positive measure. -/
theorem continuous_le_of_quartic_moment_gain
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : Y → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    {C κ : ℝ} (hC : 1 ≤ C) (hκ : 1 < κ)
    (hi : ∀ k : ℕ, Integrable (fun y => f y ^ (2 * κ ^ k)) μ)
    (hgain : ∀ k : ℕ, (∫ y, f y ^ (2 * κ ^ (k + 1)) ∂μ) ^ (1 / κ) ≤
      (C * κ ^ (4 * k)) * (∫ y, f y ^ (2 * κ ^ k) ∂μ)) :
    ∀ y, f y ≤ Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2)) * Real.sqrt (∫ y, f y ^ 2 ∂μ) := by
  let p := fun k : ℕ => 2 * κ ^ k
  let L := fun k : ℕ => ∫ y, f y ^ p k ∂μ
  let X := fun k : ℕ => L k ^ (1 / p k)
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hθ0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ0.le
  have hθ1 : κ⁻¹ < 1 := (inv_lt_one₀ hκ0).mpr hκ
  have hp : ∀ k, 0 < p k := fun k => by dsimp only [p]; positivity
  have hL : ∀ k, 0 ≤ L k := fun k => integral_nonneg fun y => Real.rpow_nonneg (hf0 y) _
  have hX : 0 ≤ X 0 := Real.rpow_nonneg (hL 0) _
  have ha : 0 ≤ Real.log C / 2 := div_nonneg (Real.log_nonneg hC) (by norm_num)
  have hb : 0 ≤ 2 * Real.log κ := mul_nonneg (by norm_num) (Real.log_nonneg hκ.le)
  have hs (k : ℕ) : X (k + 1) ≤
      Real.exp (moserIterationCost κ⁻¹ (Real.log C / 2) (2 * Real.log κ) k) * X k :=
    root_gain (hL k) (hL (k + 1)) hC0 hκ0 k (hgain k)
  let B := Real.exp (∑' j, moserIterationCost κ⁻¹ (Real.log C / 2) (2 * Real.log κ) j) * X 0
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le hX
  have hbound (k : ℕ) : L k ≤ B ^ p k := by
    have h := moser_iteration_bound hX hθ0 hθ1 ha hb hs k
    change X k ≤ B at h
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (hL k) _) h (hp k).le
    change (L k ^ (1 / p k)) ^ p k ≤ _ at h'
    rw [← Real.rpow_mul (hL k), one_div_mul_cancel (hp k).ne', Real.rpow_one] at h'
    exact h'
  have hpt : Tendsto p atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt hκ)
  have h := le_of_integral_rpow_le hB hp hpt hf hf0 hi hbound
  have hzero : X 0 = Real.sqrt (∫ y, f y ^ 2 ∂μ) := by
    simp only [X, L, p, pow_zero, mul_one]
    rw [← Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    rw [Real.rpow_two]
  have hcost := tsum_moserIterationCost hθ0 hθ1 (a := Real.log C / 2) (b := 2 * Real.log κ)
  intro y
  refine (h y).trans_eq ?_
  dsimp only [B]
  rw [hcost, hzero]
  congr 2
  have hd : 1 - κ⁻¹ ≠ 0 := (sub_pos.mpr hθ1).ne'
  field_simp [hd]

end DifferentialGeometry.Analysis.Moser
