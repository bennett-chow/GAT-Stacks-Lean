/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Lipschitz products controlled on a cutoff support. -/
noncomputable section
open Set
open scoped NNReal ENNReal

/-- Only values of the second factor on the cutoff support need to be bounded. -/
theorem lipschitzWith_mul_of_support_bound
    {X : Type*} [PseudoMetricSpace X] {χ f : X → ℝ} {A B Kχ Kf : ℝ≥0}
    (hχ : LipschitzWith Kχ χ) (hf : LipschitzWith Kf f)
    (hA : ∀ x, ‖χ x‖ ≤ A) (hB : ∀ x ∈ tsupport χ, ‖f x‖ ≤ B) :
    LipschitzWith (B * Kχ + A * Kf) (fun x => χ x * f x) := by
  have hone (x y : X) (hx : χ x ≠ 0) :
      dist (χ x * f x) (χ y * f y) ≤ (B * Kχ + A * Kf : ℝ≥0) * dist x y := by
    have hfx := hB x (subset_tsupport χ hx)
    calc
      dist (χ x * f x) (χ y * f y) =
          ‖f x * (χ x - χ y) + χ y * (f x - f y)‖ := by
        rw [dist_eq_norm]
        congr 1
        ring
      _ ≤ ‖f x‖ * ‖χ x - χ y‖ + ‖χ y‖ * ‖f x - f y‖ := by
        simpa only [norm_mul] using norm_add_le (f x * (χ x - χ y)) (χ y * (f x - f y))
      _ ≤ (B : ℝ) * ((Kχ : ℝ) * dist x y) + (A : ℝ) * ((Kf : ℝ) * dist x y) := by
        apply add_le_add
        · exact mul_le_mul hfx (by simpa only [dist_eq_norm] using hχ.dist_le_mul x y)
            (norm_nonneg _) B.coe_nonneg
        · exact mul_le_mul (hA y) (by simpa only [dist_eq_norm] using hf.dist_le_mul x y)
            (norm_nonneg _) A.coe_nonneg
      _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · simp only [hx, hy, zero_mul, dist_self]
      positivity
    · simpa only [dist_comm] using hone y x hy
  · exact hone x y hx

namespace Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- On a compact space a cutoff mix of Lipschitz functions is Lipschitz. -/
theorem exists_lipschitz_cutoff_mix
    {F G χ : X → ℝ} {A B D : ℝ≥0}
    (hF : LipschitzWith A F) (hG : LipschitzWith B G) (hχ : LipschitzWith D χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) :
    ∃ C : ℝ≥0, LipschitzWith C (fun y => G y + χ y * (F y - G y)) := by
  have hFG : LipschitzWith (A + B) (fun y => F y - G y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (F x - G x) (F y - G y) ≤ dist (F x) (F y) + dist (G x) (G y) :=
        dist_sub_sub_le _ _ _ _
      _ ≤ (A : ℝ) * dist x y + (B : ℝ) * dist x y :=
        add_le_add (hF.dist_le_mul x y) (hG.dist_le_mul x y)
      _ = _ := by simp only [NNReal.coe_add, add_mul]
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hFG.continuous.continuousOn
  let b' : ℝ≥0 := ⟨max b 0, le_max_right _ _⟩
  have hm := lipschitzWith_mul_of_support_bound (A := 1) (B := b') hχ hFG
    (fun x => by simpa only [Real.norm_of_nonneg (hχ01 x).1, NNReal.coe_one] using (hχ01 x).2)
    (fun x _ => (hb x (mem_univ x)).trans (le_max_left _ _))
  exact ⟨B + (b' * D + 1 * (A + B)), hG.add hm⟩

end Metric
