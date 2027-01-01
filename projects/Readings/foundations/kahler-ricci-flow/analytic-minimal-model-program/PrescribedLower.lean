/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ContinuousBarrier

/-! # Removal of the pole before taking the initial trace -/

open Set Filter Real
open scoped Topology

namespace Complex

variable {X : Type*} [TopologicalSpace X] {w ℓ : X → ℝ}
  {F D : ℝ × X → ℝ} {n : ℕ} {a b m M t : ℝ}

/-- One lower clock for all positive starts before half the reference
time. Its coefficient is independent of the starting pole. -/
theorem HasRegularTimes.lower_clock (sol : HasRegularTimes b F D)
    (ha : 0 < a) (hat : a < t) (ht : t ≤ b / 2) (hM : 0 ≤ M)
    (bound : ∀ r ∈ Icc a t, ∀ x, |F (r, x)| ≤ M)
    (cw : Continuous w) (bw : ∀ x, |w x| ≤ M)
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    (data : ∀ r ∈ Ioc a t, HasStaticTimeForms n a r b m F D w ℓ) (x : X) :
    F (a, x) + lowerClock n (8 * M / b + 2 * n * Real.log b - m + 1) (t - a)
      ≤ F (t, x) := by
  let C := 4 * M / b + 2 * n * Real.log b - m + 1
  let s := (t - a) / (b - a)
  let f := fun d => staticGap a t s d F w ℓ x + lowerClock n C (t - a) - d * M
  have h : f 0 ≤ 0 := by
    have cf : Continuous f := by unfold f staticGap; fun_prop
    apply le_of_tendsto (cf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd cap
    exact sol.static_barrier ha hat ht hM bound cw bw pole neg compact data hd
      (le_of_lt cap) x
  have hb : 0 < b := by linarith
  have len : 0 < b - a := by linarith
  have slope : (F (a, x) - w x) / (b - a) ≤ 4 * M / b := by
    rw [div_le_div_iff₀ len hb]
    have hi := mul_le_mul_of_nonneg_right
      (show F (a, x) - w x ≤ 2 * M by
        linarith [abs_le.mp (bound a ⟨le_rfl, hat.le⟩ x), abs_le.mp (bw x)]) hb.le
    nlinarith [mul_le_mul_of_nonneg_left (show b / 2 ≤ b - a by linarith) hM]
  have cost : s * (F (a, x) - w x) ≤ (t - a) * (4 * M / b) := by
    unfold s
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left slope (sub_nonneg.mpr hat.le)
  dsimp only [f, staticGap, C, lowerClock] at h
  unfold lowerClock
  rw [show 8 * M / b = 2 * (4 * M / b) by ring]
  linarith only [h, cost]

end Complex
