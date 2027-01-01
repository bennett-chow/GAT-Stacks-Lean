/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar steps for heat variance and entropy drop. The differential identities on the
flow, existence of the heat kernel and the passage to time zero are written mathematics.
-/

namespace RicciFlow.HeatVariance

-- BEGIN READER chord
theorem chord {V : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : 0 < b)
    (hV : ConvexOn ℝ (Set.Icc 0 b) V) (hzero : V 0 = 0) :
    V a ≤ a / b * V b := by
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb.le⟩
  have h₁ : b ∈ Set.Icc 0 b := ⟨hb.le, le_rfl⟩
  have ha' := div_nonneg ha hb.le
  have hb' := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have h := hV.2 h₀ h₁ hb' ha' (sub_add_cancel _ _)
  simpa only [smul_eq_mul, hzero, mul_zero, zero_add, div_mul_cancel₀ _ hb.ne'] using h
-- END READER chord

-- BEGIN READER tangent
theorem entropy_tangent {a b B δ : ℝ} {N W : ℝ → ℝ}
    (hb : 0 < B - b) (hsmall : b ≤ B / 2) (hδ : 0 ≤ δ)
    (hdrop : N a - N B ≤ δ) (hmono : N b ≤ N a)
    (hslope : B * N B - b * N b ≤ (B - b) * W b)
    (hpos : 0 ≤ b) :
    N a - W b ≤ 2 * δ := by
  have hB : 0 ≤ B := by linarith
  apply le_of_mul_le_mul_left _ hb
  linarith only [hslope, mul_le_mul_of_nonneg_left hdrop hB,
    mul_le_mul_of_nonneg_left hmono hpos, mul_le_mul_of_nonneg_right hsmall hδ]
-- END READER tangent

-- BEGIN READER threshold
theorem threshold {ε n δ : ℝ} (hn : 1 ≤ n)
    (he : 0 < ε) (hle : ε ≤ 1) (hd : 0 ≤ δ)
    (hs : 100 * n * δ ≤ ε ^ 3) :
    3 * δ + 2 * Real.sqrt (3 * n * δ / ε) ≤ ε := by
  have he2 : ε ^ 2 ≤ 1 := by nlinarith
  have hsmall : 100 * δ ≤ ε := by
    nlinarith [mul_le_mul_of_nonneg_right hn hd, mul_le_mul_of_nonneg_right he2 he.le]
  have hv : 3 * n * δ / ε ≤ (ε / 4) ^ 2 := by
    apply (div_le_iff₀ he).mpr
    nlinarith [pow_nonneg he.le 3]
  have hroot := (Real.sqrt_le_iff.mpr
    ⟨show 0 ≤ ε / 4 by linarith, hv⟩)
  linarith
-- END READER threshold

end RicciFlow.HeatVariance
