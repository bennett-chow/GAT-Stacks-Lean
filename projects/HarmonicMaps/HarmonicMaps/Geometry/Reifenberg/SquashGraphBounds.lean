/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.SquashGraph

/-!
# Uniform smallness for the actual stopped graph theorem

The constants are derived from the original family and cutoff derivative
budgets. No old chart, containment, or full-coverage hypothesis is discharged
by these numerical bounds; those remain the geometric induction obligations.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- A uniform choice of the original Reifenberg error implies the smallness
condition, slope at most 1/7, and scaled core curvature at most 128/343 in
`exists_squash_image_graph`. The cutoff budgets are fixed before the stage. -/
theorem squash_graph_smallness (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1)
    (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ n)
    (hsmall : (δ : ℝ) ≤ 1 / (2048 * (1 + 3 * (2000 * (M₁ : ℝ) + 4000000 * M₂)))) :
    let r := 2 * (1 / 1000 : ℝ) ^ n
    let η := (coherenceError (ball 0 1) c L x (2 * r) 10000).toReal
    let ε : ℝ≥0 := ⟨32 * η, by positivity⟩
    let M : ℝ≥0 := 2000 * M₁ + 4000000 * M₂
    let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
    (δ : ℝ) ≤ 1 / 16 ∧ η ≤ 4 * (δ : ℝ) ∧ (κ : ℝ) ≤ 1 / 8 ∧
      (κ : ℝ) / (1 - (κ : ℝ)) ≤ 1 / 7 ∧
      2 * (κ : ℝ) / (1 - (κ : ℝ)) ^ 3 ≤ 128 / 343 := by
  let r := 2 * (1 / 1000 : ℝ) ^ n
  let η := (coherenceError (ball 0 1) c L x (2 * r) 10000).toReal
  let ε : ℝ≥0 := ⟨32 * η, by positivity⟩
  let M : ℝ≥0 := 2000 * M₁ + 4000000 * M₂
  let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
  have hr : 0 < r := by dsimp [r]; positivity
  have hM : (M : ℝ) = 2000 * (M₁ : ℝ) + 4000000 * M₂ := by
    simp only [M, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hden : 0 < 2048 * (1 + 3 * (M : ℝ)) := by positivity
  have hδbudget : (δ : ℝ) * (2048 * (1 + 3 * (M : ℝ))) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    rwa [hM]
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    nlinarith [mul_nonneg δ.coe_nonneg M.coe_nonneg]
  have hη : η ≤ 4 * (δ : ℝ) := by
    have h := hF.coherenceError_le (by linarith) hx (by positivity : 0 < 2 * r)
      (by dsimp [r] at *; linarith : c x ≤ 2 * r) (by norm_num : (10 : ℝ) ≤ 10000)
      (by norm_num : (10000 : ℝ) ≤ 10 ^ 13)
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at he
    exact he
  have hκ : (κ : ℝ) ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ 64 * (1 + 3 * (M : ℝ)))
    change (1 + 3 * (M : ℝ)) * (2 * (32 * η)) ≤ 1 / 8
    nlinarith
  have hpos : 0 < 1 - (κ : ℝ) := by linarith
  refine ⟨hδ, hη, hκ, ?_, ?_⟩
  · apply (div_le_iff₀ hpos).mpr
    linarith
  · apply (div_le_iff₀ (pow_pos hpos 3)).mpr
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8)
      (show (7 / 8 : ℝ) ≤ 1 - (κ : ℝ) by linarith) 3
    nlinarith

end Reifenberg.CutoffData
