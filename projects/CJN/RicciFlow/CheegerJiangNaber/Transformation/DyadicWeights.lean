/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The exact dyadic weighted pinching expression in Theorem 7.2. -/

noncomputable section
open Filter Finset
open scoped ENNReal Topology

namespace CheegerJiangNaber

/-- The source scales `r_j = 2^(-j)`. -/
def dyadicScale (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

theorem dyadicScale_pos (j : ℕ) : 0 < dyadicScale j := pow_pos (by norm_num) j

theorem dyadicScale_le_one (j : ℕ) : dyadicScale j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The sum over precisely the dyadic radii in `[s,1]`, with real exponent γ.
An extended nonnegative sum keeps an empty pinching family visible. -/
def dyadicPinchingSum (e : ℝ → ℝ≥0∞) (γ s : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, if s ≤ dyadicScale j then
    ENNReal.ofReal (Real.rpow (s / dyadicScale j) γ) * e (dyadicScale j) else 0

/-- At positive `s` the displayed sum has only finitely many active scales. -/
theorem dyadicPinchingSum_eq_finite (e : ℝ → ℝ≥0∞) (γ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, dyadicPinchingSum e γ s = ∑ j ∈ range N,
      if s ≤ dyadicScale j then
        ENNReal.ofReal (Real.rpow (s / dyadicScale j) γ) * e (dyadicScale j) else 0 := by
  have hlim : Tendsto dyadicScale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hs))
  refine ⟨N, tsum_eq_sum (fun j hj => ?_)⟩
  have hNj : N ≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
  exact ite_eq_right (not_le.mpr (hN j hNj))

/-- Finite pinching at every active scale makes the dyadic weighted sum finite. -/
theorem dyadicPinchingSum_lt_top (e : ℝ → ℝ≥0∞) (γ : ℝ) {s : ℝ} (hs : 0 < s)
    (he : ∀ j, s ≤ dyadicScale j → e (dyadicScale j) < ⊤) :
    dyadicPinchingSum e γ s < ⊤ := by
  obtain ⟨N, hN⟩ := dyadicPinchingSum_eq_finite e γ hs
  rw [hN]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  split_ifs with h
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (he j h)
  · exact ENNReal.zero_lt_top

end CheegerJiangNaber
