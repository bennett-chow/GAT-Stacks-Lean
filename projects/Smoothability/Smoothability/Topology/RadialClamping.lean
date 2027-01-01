/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.ContinuousOn

/-! # Radial clamping away from the origin -/

public section

noncomputable section

open Set Metric

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Move points of a punctured ball radially to its boundary and fix the exterior. -/
@[expose] def radialClamp (r : ℝ) (v : E) : E := max 1 (r / ‖v‖) • v

/-- Clamping fixes every point already outside the open ball. -/
theorem radialClamp_eq_self {r : ℝ} {v : E} (hv : v ≠ 0) (hr : r ≤ ‖v‖) :
    radialClamp r v = v := by
  rw [radialClamp, max_eq_left ((div_le_one (norm_pos_iff.mpr hv)).mpr hr), one_smul]

/-- The radial coordinate is clamped exactly to the larger of the old norm and the radius. -/
theorem norm_radialClamp (r : ℝ) {v : E} (hv : v ≠ 0) :
    ‖radialClamp r v‖ = max ‖v‖ r := by
  have hd : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hr : r ≤ ‖v‖
  · rw [radialClamp_eq_self hv hr, max_eq_left hr]
  · have hrd : ‖v‖ ≤ r := le_of_not_ge hr
    rw [radialClamp, max_eq_right ((one_le_div hd).mpr hrd), norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos (hd.trans_le hrd) hd),
      div_mul_cancel₀ _ hd.ne', max_eq_right hrd]

/-- The interpolation from a nonzero point to its radial clamp stays away from zero. -/
theorem zero_notMem_segment_radialClamp (r : ℝ) {v : E} (hv : v ≠ 0) :
    (0 : E) ∉ segment ℝ v (radialClamp r v) := by
  rintro ⟨a, b, ha, hb, hab, he⟩
  have hc : 0 < a + b * max 1 (r / ‖v‖) := by
    have h := mul_le_mul_of_nonneg_left (le_max_left 1 (r / ‖v‖)) hb
    linarith
  have he' : (a + b * max 1 (r / ‖v‖)) • v = 0 := by
    simpa only [radialClamp, add_smul, mul_smul] using he
  exact (smul_ne_zero hc.ne' hv) he'

/-- Clamping and its straight-line interpolation remain in any chart target containing
the closed ball, and never cross the deleted origin. -/
theorem segment_radialClamp_subset {r : ℝ} {v : E} (hv : v ≠ 0)
    {T : Set E} (hvT : v ∈ T) (hball : closedBall (0 : E) r ⊆ T) :
    segment ℝ v (radialClamp r v) ⊆ T \ {0} := by
  intro z hz
  refine ⟨?_, fun h => zero_notMem_segment_radialClamp r hv (h ▸ hz)⟩
  by_cases hr : r ≤ ‖v‖
  · rw [radialClamp_eq_self hv hr, segment_same] at hz
    exact (mem_singleton_iff.mp hz) ▸ hvT
  · apply hball
    have hvball : v ∈ closedBall (0 : E) r := by
      simpa only [mem_closedBall, dist_zero_right] using (le_of_not_ge hr)
    have hcball : radialClamp r v ∈ closedBall (0 : E) r := by
      simp only [mem_closedBall, dist_zero_right, norm_radialClamp r hv,
        max_le_iff, le_rfl, and_true]
      exact le_of_not_ge hr
    exact (convex_closedBall (0 : E) r).segment_subset hvball hcball hz

/-- The clamp is continuous on the punctured space. -/
theorem continuousOn_radialClamp (r : ℝ) : ContinuousOn (radialClamp (E := E) r) {0}ᶜ := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.max (continuousAt_const.div continuous_norm.continuousAt
    (norm_ne_zero_iff.mpr hv))).smul continuousAt_id

end Smoothability
