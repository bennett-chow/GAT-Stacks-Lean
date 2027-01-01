/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Explicit dimension-independent geometric error parameters for a one-coordinate product.
-/

noncomputable section
namespace CheegerJiangNaber
/-- One small scalar controls every geometric error in the buffered
coordinate-product construction. -/
def coordinateProductParameter (θ : ℝ) : ℝ :=
  min (1 / 1073741824) ((θ / 1048576) ^ 2)
/-- Explicit geometric error choices satisfy the required ball buffers
and the requested relative GH accuracy. -/
theorem coordinateProductParameter_bounds {θ : ℝ} (hθ : 0 < θ) :
    let s := coordinateProductParameter θ
    0 < s ∧ s ≤ 1 / 4096 ∧ s ≤ 1 / 8 ∧ s ^ 2 ≤ 1 / 2 ∧
      Real.sqrt (18 * s ^ 2 + 38 * s ^ 2 + 4 * s ^ 2) + 2 * s ≤ 1 / 4096 ∧
      (1 / 4096 + Real.sqrt ((2 * s + s) ^ 2 + 36 * s ^ 2 + 76 * s ^ 2 +
        4 * s ^ 2 + 2 * s + s) + s +
        Real.sqrt (18 * s ^ 2 + 38 * s ^ 2 + 4 * s ^ 2) ≤ 1 / 512) ∧
      2 * Real.sqrt ((2 * s + s) ^ 2 + 36 * s ^ 2 + 76 * s ^ 2 +
        4 * s ^ 2 + 2 * s + s) +
        9 * Real.sqrt (18 * s ^ 2 + 38 * s ^ 2 + 4 * s ^ 2) / 2 + 12 * s ≤ θ / 4096 := by
  let s := coordinateProductParameter θ
  have hs : 0 < s := by dsimp [s, coordinateProductParameter]; positivity
  have hsBound : s ≤ 1 / 1073741824 := min_le_left _ _
  have hsθ : s ≤ (θ / 1048576) ^ 2 := min_le_right _ _
  have hs1 : s ≤ 1 := by linarith only [hsBound]
  have hroot : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hrootSq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsRoot : s ≤ Real.sqrt s := by
    nlinarith only [hroot, hrootSq, mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hrootBound : Real.sqrt s ≤ 1 / 32768 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by
    norm_num
    exact hsBound⟩
  have hrootθ : Real.sqrt s ≤ θ / 1048576 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hsθ⟩
  have hd : Real.sqrt (18 * s ^ 2 + 38 * s ^ 2 + 4 * s ^ 2) ≤ 8 * s := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [sq_nonneg s]
  have he : Real.sqrt ((2 * s + s) ^ 2 + 36 * s ^ 2 + 76 * s ^ 2 +
      4 * s ^ 2 + 2 * s + s) ≤ 12 * Real.sqrt s := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [hrootSq, mul_nonneg hs.le (sub_nonneg.mpr hs1), hs.le]
  refine ⟨hs, by linarith only [hsBound], by linarith only [hsBound], ?_, ?_, ?_, ?_⟩
  · nlinarith only [hs, hsBound]
  · linarith only [hd, hsBound]
  · linarith only [he, hd, hsBound, hrootBound]
  · linarith only [he, hd, hsRoot, hrootθ, hθ]
end CheegerJiangNaber
