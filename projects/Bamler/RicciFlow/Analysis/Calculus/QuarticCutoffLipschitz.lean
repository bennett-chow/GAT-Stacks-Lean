/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.QuarticCutoff
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The quartic cutoff is Lipschitz

`Real.quarticCutoff x = max 0 (1 - (max 0 x)²)²` is `2`-Lipschitz on `ℝ`
(`Real.lipschitzWith_quarticCutoff`). It factors as `t ↦ (1 - t²)²` after the clamp
`x ↦ min 1 (max 0 x)` onto `[0, 1]`, and on `[0, 1]`
`|(1 - s²)² - (1 - t²)²| = |s - t| (s + t)(2 - s² - t²) ≤ 2 |s - t|`, because
`p (2 - p² / 2) ≤ 2` for `p = s + t ≥ 0` (the sharp constant is `8 / (3 √3) ≈ 1.54`).
-/

open Set

namespace Real

/-- On `[0, 1]` the polynomial `t ↦ (1 - t²)²` is `2`-Lipschitz. -/
theorem abs_one_sub_sq_sq_sub_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 - s ^ 2) ^ 2 - (1 - t ^ 2) ^ 2| ≤ 2 * |s - t| := by
  have hfac : (1 - s ^ 2) ^ 2 - (1 - t ^ 2) ^ 2 =
      (s - t) * (-((s + t) * (2 - s ^ 2 - t ^ 2))) := by ring
  have hp : 0 ≤ s + t := add_nonneg hs.1 ht.1
  have hq : 0 ≤ 2 - s ^ 2 - t ^ 2 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hlo : 0 ≤ (s + t) * (2 - s ^ 2 - t ^ 2) := mul_nonneg hp hq
  have hhi : (s + t) * (2 - s ^ 2 - t ^ 2) ≤ 2 := by
    nlinarith [mul_nonneg hp (sq_nonneg (s + t - 1)), sq_nonneg (s + t - 5 / 4),
      mul_nonneg hp (sq_nonneg (s - t))]
  rw [hfac, abs_mul, abs_neg, abs_of_nonneg hlo, mul_comm]
  exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)

/-- The quartic cutoff is the polynomial `(1 - t²)²` after the clamp onto `[0, 1]`. -/
theorem quarticCutoff_eq_clamp (x : ℝ) :
    quarticCutoff x = (1 - (min 1 (max 0 x)) ^ 2) ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [quarticCutoff_eq_one hx, max_eq_left hx, min_eq_right zero_le_one]
    norm_num
  rcases le_total x 1 with hx1 | hx1
  · rw [quarticCutoff_eq_polynomial ⟨hx, hx1⟩, max_eq_right hx, min_eq_right hx1]
  · rw [quarticCutoff_eq_zero hx1, max_eq_right hx, min_eq_left hx1]
    norm_num

/-- **The quartic cutoff is `2`-Lipschitz.** -/
theorem lipschitzWith_quarticCutoff : LipschitzWith 2 quarticCutoff := by
  have hc : LipschitzWith 1 (fun x : ℝ => min 1 (max 0 x)) :=
    (LipschitzWith.id.const_max 0).const_min 1
  have hmem (x : ℝ) : min 1 (max 0 x) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hxy := hc.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hxy
  rw [Real.dist_eq, Real.dist_eq, quarticCutoff_eq_clamp, quarticCutoff_eq_clamp,
    NNReal.coe_ofNat]
  exact (abs_one_sub_sq_sq_sub_le (hmem x) (hmem y)).trans (by linarith)

/-- Real form of `lipschitzWith_quarticCutoff`: `|φ x - φ y| ≤ 2 |x - y|`. -/
theorem abs_quarticCutoff_sub_le (x y : ℝ) :
    |quarticCutoff x - quarticCutoff y| ≤ 2 * |x - y| := by
  have h := lipschitzWith_quarticCutoff.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at h

end Real
