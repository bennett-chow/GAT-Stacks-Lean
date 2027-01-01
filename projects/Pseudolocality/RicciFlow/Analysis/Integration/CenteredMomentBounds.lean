/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! # Uniform bounds for centered moments with a positive majorant -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace RicciFlow.Analysis.Integration

/-- A positive integrable majorant controls the actual signed integral. -/
theorem abs_integral_le_majorant_mass
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f L : X → ℝ} {D C : ℝ}
    (hf : Integrable f μ) (hL : Integrable L μ) (hD : 0 ≤ D)
    (hmass : (∫ y, L y ∂μ) ≤ C) (hb : ∀ y, |f y| ≤ D * L y) :
    |∫ y, f y ∂μ| ≤ D * C := by
  calc
    _ ≤ ∫ y, |f y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, D * L y ∂μ := integral_mono hf.abs (hL.const_mul D) hb
    _ = D * ∫ y, L y ∂μ := integral_const_mul D L
    _ ≤ D * C := mul_le_mul_of_nonneg_left hmass hD

/-- Centering removes the possibly unbounded absolute size of a continuous
weight. Only its oscillation on the positive majorant's support is required. -/
theorem centered_integral_le_majorant_mass
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f L φ : X → ℝ} {c R D C : ℝ}
    (hf : Integrable f μ) (hφf : Integrable (fun y => φ y * f y) μ)
    (hL : Integrable L μ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hmass : (∫ y, L y ∂μ) ≤ C) (hb : ∀ y, |f y| ≤ D * L y)
    (hosc : ∀ y, L y ≠ 0 → |φ y - c| ≤ R) :
    |(∫ y, φ y * f y ∂μ) - c * (∫ y, f y ∂μ)| ≤ (R * D) * C := by
  have hi : Integrable (fun y => (φ y - c) * f y) μ := by
    convert hφf.sub (hf.const_mul c) using 1
    ext y
    exact sub_mul (φ y) c (f y)
  have he : (∫ y, (φ y - c) * f y ∂μ) =
      (∫ y, φ y * f y ∂μ) - c * (∫ y, f y ∂μ) := by
    simp only [sub_mul, integral_sub hφf (hf.const_mul c), integral_const_mul]
  rw [← he]
  apply abs_integral_le_majorant_mass μ hi hL (mul_nonneg hR hD) hmass
  intro y
  by_cases hy : L y = 0
  · have hf0 : f y = 0 := abs_nonpos_iff.mp (by simpa only [hy, mul_zero] using hb y)
    simp only [hf0, hy, mul_zero, abs_zero, le_refl]
  · rw [abs_mul]
    calc
      _ ≤ R * (D * L y) :=
        mul_le_mul (hosc y hy) (hb y) (abs_nonneg _) hR
      _ = (R * D) * L y := by ring

/-- An approximate distance value has uniformly bounded oscillation on a ball
about the averaging point. -/
theorem distance_weight_centered_bound
    {X : Type*} [PseudoMetricSpace X] (p x y : X) {c r R : ℝ}
    (hc : |c - dist p x| ≤ r) (hy : dist x y ≤ R) :
    |dist p y - c| ≤ R + r := by
  calc
    _ = |(dist p y - dist p x) + (dist p x - c)| := by congr 1; ring
    _ ≤ |dist p y - dist p x| + |dist p x - c| := abs_add_le _ _
    _ ≤ dist y x + r := add_le_add
      (by simpa only [dist_comm] using abs_dist_sub_le y x p) (by rwa [abs_sub_comm])
    _ ≤ R + r := add_le_add (by rwa [dist_comm]) le_rfl

end RicciFlow.Analysis.Integration
