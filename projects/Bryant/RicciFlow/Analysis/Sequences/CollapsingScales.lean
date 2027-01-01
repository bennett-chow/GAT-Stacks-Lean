/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Radius growth and curvature decay for collapsing rescalings -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace RicciFlow.Analysis.Sequences

/-- Dividing expanding radii by positive numbers at most one retains expansion. -/
theorem tendsto_radius_div_small_atTop (R r : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1) :
    Tendsto (fun i => R i / r i) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ hR
  filter_upwards [hR.eventually (eventually_ge_atTop (0 : ℝ))] with i hi
  exact (le_div_iff₀ (hr i)).mpr (by nlinarith [hr1 i])

/-- The curvature coefficient of an inverse-square collapsing rescaling tends
to zero, with the same real radius sequence. -/
theorem tendsto_curvature_coefficient_zero (K : ℝ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => K * r i ^ 2) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    (tendsto_const_nhds.mul (hr.pow 2) :
      Tendsto (fun i => K * r i ^ 2) atTop (𝓝 (K * (0 : ℝ) ^ 2)))

end RicciFlow.Analysis.Sequences
