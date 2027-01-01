/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! Endpoint calibration from almost unit scalar increments and bounded displacement. -/
noncomputable section
namespace Metric

/-- Almost unit increments in both directions produce endpoint calibration,
quantitative remoteness and small excess, for the same original function. -/
theorem calibrated_poles_of_almost_unit_increments
    {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (o x qMinus qPlus : X)
    {C L ρ E : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hbase : |f o - f x| ≤ C * ρ)
    (hminus : |f x - f qMinus - L| ≤ E)
    (hplus : |f qPlus - f x - L| ≤ E)
    (hdminus : dist qMinus o ≤ ρ + C * L)
    (hdplus : dist qPlus o ≤ ρ + C * L)
    (hlipminus : f o - f qMinus ≤ C * dist qMinus o)
    (hlipplus : f qPlus - f o ≤ C * dist qPlus o)
    (hlipacross : f qPlus - f qMinus ≤ C * dist qMinus qPlus) :
    |f o - f qMinus - dist qMinus o| ≤ E + (C + 1) * ρ + (C - 1) * C * L ∧
    |f qPlus - f o - dist qPlus o| ≤ E + (C + 1) * ρ + (C - 1) * C * L ∧
    L - E - C * ρ ≤ C * dist qMinus o ∧
    L - E - C * ρ ≤ C * dist qPlus o ∧
    dist qMinus o + dist qPlus o - dist qMinus qPlus ≤
      2 * C * ρ + 2 * (C ^ 2 - 1) * L + 2 * E := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hminus
  have hC0 : 0 ≤ C := by linarith
  have hCL : 0 ≤ (C - 1) ^ 2 * L := mul_nonneg (sq_nonneg _) hL
  have hm := mul_le_mul_of_nonneg_left hdminus (sub_nonneg.mpr hC)
  have hp := mul_le_mul_of_nonneg_left hdplus (sub_nonneg.mpr hC)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hbase
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hminus
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hplus
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply abs_le.mpr
    constructor <;> nlinarith
  · apply abs_le.mpr
    constructor <;> nlinarith
  · linarith
  · linarith
  · have hexcess : 0 ≤ dist qMinus o + dist qPlus o - dist qMinus qPlus := by
      have ht := dist_triangle qMinus o qPlus
      rw [dist_comm o qPlus] at ht
      linarith
    have hscale := mul_nonneg (sub_nonneg.mpr hC) hexcess
    have hmC := mul_le_mul_of_nonneg_left hdminus hC0
    have hpC := mul_le_mul_of_nonneg_left hdplus hC0
    nlinarith
end Metric
