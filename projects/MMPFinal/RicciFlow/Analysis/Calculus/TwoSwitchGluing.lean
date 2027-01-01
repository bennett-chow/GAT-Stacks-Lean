/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth real profiles with two germ-compatible switches -/
noncomputable section
open Set Filter Topology
open scoped ContDiff

/-- Two switches preserve smoothness from actual equality germs, even when the
negative-side extension agrees with the middle function only arbitrarily near zero. -/
theorem two_switch_smooth {u v w : ℝ → ℝ} {d l c : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hcd : c < d) (hlc : l < c)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiffOn ℝ ∞ v (Ioo (-d) d))
    (hw : ContDiffOn ℝ ∞ w (Ioi l))
    (hzero : u =ᶠ[𝓝 0] v) (hjoin : v =ᶠ[𝓝 c] w) :
    let G := fun x => if x ≤ 0 then u x else if x ≤ c then v x else w x
    ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 0] v ∧ G =ᶠ[𝓝 c] v := by
  let G := fun x => if x ≤ 0 then u x else if x ≤ c then v x else w x
  have hz : G =ᶠ[𝓝 0] v := by
    filter_upwards [hzero, Iio_mem_nhds hc] with x he hx
    change x < c at hx
    by_cases h : x ≤ 0
    · simp [G, h, he]
    · simp [G, h, hx.le]
  have hj : G =ᶠ[𝓝 c] v := by
    filter_upwards [hjoin, Ioi_mem_nhds hc] with x he hx
    change 0 < x at hx
    by_cases h : x ≤ c
    · simp [G, not_le_of_gt hx, h]
    · simp [G, not_le_of_gt hx, h, he]
  refine ⟨?_, hz, hj⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · apply hu.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hneg] with y hy
    change y < 0 at hy
    simp [hy.le]
  · exact (hv.contDiffAt (Ioo_mem_nhds (by linarith) hd)).congr_of_eventuallyEq hz
  · rcases lt_trichotomy x c with hlt | rfl | hgt
    · apply (hv.contDiffAt (Ioo_mem_nhds (by linarith) (hlt.trans hcd))).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hpos hlt] with y hy
      simp [not_le_of_gt hy.1, hy.2.le]
    · exact (hv.contDiffAt (Ioo_mem_nhds (by linarith) hcd)).congr_of_eventuallyEq hj
    · apply (hw.contDiffAt (Ioi_mem_nhds (hlc.trans hgt))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      change c < y at hy
      simp [not_le_of_gt (hc.trans hy), not_le_of_gt hy]
