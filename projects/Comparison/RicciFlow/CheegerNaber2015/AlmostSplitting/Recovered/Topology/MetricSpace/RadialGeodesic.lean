/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Path
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Ring

/-! Exact radial truncation along a constant-speed metric path. -/

noncomputable section
open Set Metric
namespace Metric

/-- A geodesic from p to x gives the exact radial truncation at every nonnegative radius. -/
theorem exists_radial_point_of_geodesic
    {Y : Type*} [PseudoMetricSpace Y] (p x : Y)
    (γ : Path p x) (hγ : ∀ s t, dist (γ s) (γ t) = dist s t * dist p x)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ z : Y, dist z p = min R (dist x p) ∧ dist z x = max (dist x p - R) 0 := by
  by_cases hx : dist x p ≤ R
  · refine ⟨x, (min_eq_right hx).symm, ?_⟩
    rw [dist_self, max_eq_right (sub_nonpos.mpr hx)]
  have hxR : R < dist x p := lt_of_not_ge hx
  have hD : 0 < dist p x := by rw [dist_comm]; exact hR.trans_lt hxR
  let t : unitInterval := ⟨R / dist p x, div_nonneg hR hD.le,
    (div_le_one hD).mpr (by simpa only [dist_comm] using hxR.le)⟩
  have ht0 : dist t (0 : unitInterval) = R / dist p x := by
    change |R / dist p x - 0| = R / dist p x
    rw [sub_zero, abs_of_nonneg (div_nonneg hR hD.le)]
  have ht1 : dist t (1 : unitInterval) = 1 - R / dist p x := by
    change |R / dist p x - 1| = 1 - R / dist p x
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    ring
  refine ⟨γ t, ?_, ?_⟩
  · have hh := hγ t 0
    rw [γ.source, ht0, div_mul_cancel₀ _ hD.ne'] at hh
    rw [min_eq_left hxR.le]
    exact hh
  · have hh := hγ t 1
    rw [γ.target, ht1, sub_mul, one_mul, div_mul_cancel₀ _ hD.ne', dist_comm p x] at hh
    rw [max_eq_left (sub_nonneg.mpr hxR.le)]
    exact hh
end Metric
