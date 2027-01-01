/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! Bounded smooth scalar profiles fixing a prescribed bounded interval. -/
noncomputable section
open Set
open scoped ContDiff NNReal
namespace Real

/-- A compact smooth Lipschitz profile fixes the entire prescribed interval,
vanishes at zero, and exceeds its size by at most the chosen positive margin. -/
theorem exists_smooth_lipschitz_bounded_eq_id {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ (φ : ℝ → ℝ) (L : ℝ≥0), ContDiff ℝ ∞ φ ∧ LipschitzWith L φ ∧
      φ 0 = 0 ∧ (∀ t, |t| ≤ A → φ t = t) ∧ (∀ t, |φ t| ≤ A + ε) := by
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := A + ε / 2
      rOut := A + ε
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let φ : ℝ → ℝ := fun t => χ t * t
  have hs : ContDiff ℝ ∞ φ := χ.contDiff.mul contDiff_id
  have hc : HasCompactSupport φ := χ.hasCompactSupport.mul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  refine ⟨φ, L, hs, hL, ?_, ?_, ?_⟩
  · simp [φ]
  · intro t ht
    have hx : χ t = 1 := χ.one_of_mem_closedBall (by
      change dist t 0 ≤ A + ε / 2
      rw [Real.dist_eq, sub_zero]
      linarith)
    simp only [φ, hx, one_mul]
  · intro t
    by_cases ht : |t| < A + ε
    · calc
        |φ t| = χ t * |t| := by simp only [φ, abs_mul, abs_of_nonneg χ.nonneg]
        _ ≤ |t| := mul_le_of_le_one_left (abs_nonneg _) χ.le_one
        _ ≤ A + ε := ht.le
    · have hx : χ t = 0 := by
        apply Function.notMem_support.mp
        rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact ht
      simp only [φ, hx, zero_mul, abs_zero]
      positivity
end Real
