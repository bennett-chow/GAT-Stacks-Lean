/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic

/-! Gluing local extensions with errors controlled relative to pair separation. -/
noncomputable section
open Set
open scoped NNReal

/-- Local errors may vary between patches. If their sum is bounded by
eta times the separation of points in different patches, the global Lipschitz
loss is at most eta. A common error bound controls the resulting function
everywhere, while every local patch value is preserved. -/
theorem LipschitzWith.exists_relative_error_gluing
    {Z ι : Type*} [PseudoMetricSpace Z] {H : Z → ℝ} {L η B : ℝ≥0}
    (hH : LipschitzWith L H) (T : ι → Set Z) (F : ι → Z → ℝ) (ε : ι → ℝ≥0)
    (hF : ∀ j, LipschitzOnWith L (F j) (T j)) (hB : ∀ j, ε j ≤ B)
    (hrelative : ∀ j k, j ≠ k → ∀ x ∈ T j, ∀ y ∈ T k,
      (ε j : ℝ) + ε k ≤ (η : ℝ) * dist x y)
    (hclose : ∀ j x, x ∈ T j → |F j x - H x| ≤ ε j) :
    ∃ G : Z → ℝ, LipschitzWith (L + η) G ∧
      (∀ j x, x ∈ T j → G x = F j x) ∧
      ∀ x, |G x - H x| ≤ B := by
  classical
  let S := {x : Z | ∃ j, x ∈ T j}
  let f : Z → ℝ := fun x => if hx : ∃ j, x ∈ T j then F hx.choose x else H x
  have feq (j : ι) (x : Z) (hx : x ∈ T j) : f x = F j x := by
    have hex : ∃ k, x ∈ T k := ⟨j, hx⟩
    have hv : F hex.choose x = F j x := by
      by_cases hj : hex.choose = j
      · rw [hj]
      · have hh := hrelative hex.choose j hj x hex.choose_spec x hx
        rw [dist_self, mul_zero] at hh
        have h1 := hclose hex.choose x hex.choose_spec
        have h2 := hclose j x hx
        have h3 := abs_sub_le (F hex.choose x) (H x) (F j x)
        rw [abs_sub_comm (H x) (F j x)] at h3
        apply sub_eq_zero.mp
        apply abs_nonpos_iff.mp
        linarith
    simpa only [f, dite_eq_left hex] using hv
  let C : ℝ≥0 := L + η
  have hLC : L ≤ C := le_add_of_nonneg_right (by positivity)
  have hLip : LipschitzOnWith C f S := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨j, hx⟩ y ⟨k, hy⟩
    rw [feq j x hx, feq k y hy]
    by_cases hjk : j = k
    · subst k
      simpa only [Real.dist_eq] using ((hF j).weaken hLC).dist_le_mul x hx y hy
    · have hcross : |F j x - F k y| ≤ (L : ℝ) * dist x y + ε j + ε k := by
        have hh : |H x - H y| ≤ (L : ℝ) * dist x y := by
          simpa only [Real.dist_eq] using hH.dist_le_mul x y
        have h1 := abs_sub_le (F j x) (H x) (F k y)
        have h2 := abs_sub_le (H x) (H y) (F k y)
        have h3 := hclose j x hx
        have h4 : |H y - F k y| ≤ ε k := by
          simpa only [abs_sub_comm] using hclose k y hy
        linarith
      have hgap := hrelative j k hjk x hx y hy
      change |F j x - F k y| ≤ ((L : ℝ) + η) * dist x y
      nlinarith
  obtain ⟨f₀, hf₀, heq⟩ := hLip.extend_real
  let G : Z → ℝ := fun x => max (H x - B) (min (H x + B) (f₀ x))
  have hlower : LipschitzWith C (fun x => H x - B) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using (hH.weaken hLC).dist_le_mul x y
  have hupper : LipschitzWith C (fun x => H x + B) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using (hH.weaken hLC).dist_le_mul x y
  refine ⟨G, ?_, ?_, ?_⟩
  · simpa only [max_self] using hlower.max (hupper.min hf₀)
  · intro j x hx
    have hfval : f₀ x = F j x := (heq ⟨j, hx⟩).symm.trans (feq j x hx)
    have habs := abs_le.mp ((hclose j x hx).trans (show (ε j : ℝ) ≤ B from hB j))
    dsimp only [G]
    rw [hfval, min_eq_right (by linarith : F j x ≤ H x + B),
      max_eq_right (by linarith : H x - B ≤ F j x)]
  · intro x
    apply abs_le.mpr
    have hlo : H x - B ≤ G x := le_max_left _ _
    have hup : G x ≤ H x + B := max_le (by linarith [B.coe_nonneg]) (min_le_left _ _)
    constructor <;> linarith
