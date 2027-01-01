/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! Calibrated distant poles identify a given scalar function with both distance coordinates. -/
noncomputable section
namespace Metric

/-- Endpoint calibration and one-sided Lipschitz errors identify the original
scalar function with the two normalized distance functions, up to excess. -/
theorem abs_sub_normalized_dist_le_of_calibrated_poles
    {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (o qMinus qPlus x : X)
    {η κ ζ : ℝ}
    (hminus : |f o - f qMinus - dist qMinus o| ≤ η)
    (hplus : |f qPlus - f o - dist qPlus o| ≤ η)
    (hLipMinus : f x - f qMinus ≤ dist qMinus x + κ)
    (hLipPlus : f qPlus - f x ≤ dist qPlus x + κ)
    (hexcess : dist qMinus x + dist qPlus x - dist qMinus qPlus ≤ ζ) :
    |f x - f o - (dist qMinus x - dist qMinus o)| ≤ η + κ + ζ ∧
      |-(f x - f o) - (dist qPlus x - dist qPlus o)| ≤ η + κ + ζ := by
  have hbase := dist_triangle qMinus o qPlus
  rw [dist_comm o qPlus] at hbase
  have hx := dist_triangle qMinus x qPlus
  rw [dist_comm x qPlus] at hx
  have hζ : 0 ≤ ζ := by linarith
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hminus
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hplus
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith
end Metric
