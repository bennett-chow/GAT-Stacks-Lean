/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Bounded Lipschitz quadratic profiles for actual Poisson upper barriers. -/
noncomputable section
open Set
open scoped ContDiff NNReal ENNReal
namespace DifferentialGeometry.Analysis

/-- A quadratic rising from 1-cs² at the center and capped at one at radius s. -/
def clippedQuadraticProfile (c s t : ℝ) : ℝ :=
  1 - c * s ^ 2 + c * (max 0 (min s t)) ^ 2

/-- The clipped quadratic is globally Lipschitz, takes values in [0,1], and
has its exact quadratic formula before radius s and constant value after it. -/
theorem clipped_quadratic_profile_properties {c s : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∃ L : ℝ≥0, LipschitzWith L (clippedQuadraticProfile c s)) ∧
    (∀ t, clippedQuadraticProfile c s t ∈ Icc 0 1) ∧
    (∀ t, s ≤ t → clippedQuadraticProfile c s t = 1) ∧
    (∀ t ∈ Icc 0 s, clippedQuadraticProfile c s t = 1 - c * s ^ 2 + c * t ^ 2) ∧
    ∀ t, 0 ≤ t → clippedQuadraticProfile c s t ≤ 1 - c * s ^ 2 + c * t ^ 2 := by
  let κ := fun t : ℝ => max 0 (min s t)
  have hκ (t : ℝ) : κ t ∈ Icc 0 s :=
    ⟨le_max_left _ _, max_le hs (min_le_left _ _)⟩
  have hκL : LipschitzWith 1 κ := (LipschitzWith.id.const_min s).const_max 0
  let p := fun t : ℝ => 1 - c * s ^ 2 + c * t ^ 2
  have hp : ContDiff ℝ ∞ p := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  obtain ⟨L, hL⟩ := hp.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0 : ℝ) s) isCompact_Icc
  have hclipL : LipschitzWith L (clippedQuadraticProfile c s) := by
    intro t r
    have hh := hL (hκ t) (hκ r)
    have hκdist : edist (κ t) (κ r) ≤ edist t r := by
      simpa only [ENNReal.coe_one, one_mul] using hκL t r
    exact hh.trans (mul_le_mul' (le_refl (L : ℝ≥0∞)) hκdist)
  refine ⟨⟨L, hclipL⟩, ?_, ?_, ?_, ?_⟩
  · intro t
    have hks : κ t ^ 2 ≤ s ^ 2 := (sq_le_sq₀ (hκ t).1 hs).mpr (hκ t).2
    have hss : s ^ 2 ≤ 1 := by nlinarith
    have hcs := mul_le_mul_of_nonneg_left hss hc
    have hcs' := mul_le_mul_of_nonneg_left hks hc
    have hk0 := mul_nonneg hc (sq_nonneg (κ t))
    change 0 ≤ 1 - c * s ^ 2 + c * κ t ^ 2 ∧ 1 - c * s ^ 2 + c * κ t ^ 2 ≤ 1
    constructor <;> linarith
  · intro t ht
    simp only [clippedQuadraticProfile, min_eq_left ht, max_eq_right hs]
    ring
  · intro t ht
    simp only [clippedQuadraticProfile, min_eq_right ht.2, max_eq_right ht.1]
  · intro t ht
    have hkt : κ t ≤ t := max_le ht (min_le_right _ _)
    have hsq := (sq_le_sq₀ (hκ t).1 ht).mpr hkt
    change 1 - c * s ^ 2 + c * κ t ^ 2 ≤ 1 - c * s ^ 2 + c * t ^ 2
    linarith [mul_le_mul_of_nonneg_left hsq hc]
end DifferentialGeometry.Analysis
