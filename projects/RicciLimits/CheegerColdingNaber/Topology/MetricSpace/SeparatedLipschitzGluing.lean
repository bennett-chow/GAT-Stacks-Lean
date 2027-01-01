/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic

/-! Separated local extensions glued with explicit global distortion and uniform error. -/
noncomputable section
open Set
open scoped NNReal

/-- Local functions on uniformly separated regions admit a global extension
which preserves every local value and stays uniformly close to the original
function. The only Lipschitz loss is twice the approximation error divided by
the separation. Clipping the McShane extension supplies the global error bound. -/
theorem LipschitzWith.exists_separated_gluing
    {Z ι : Type*} [MetricSpace Z] {H : Z → ℝ} {L ε d : ℝ≥0}
    (hH : LipschitzWith L H) (hd : 0 < d)
    (T : ι → Set Z) (F : ι → Z → ℝ)
    (hF : ∀ j, LipschitzOnWith L (F j) (T j))
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ T j, ∀ y ∈ T k, (d : ℝ) ≤ dist x y)
    (hclose : ∀ j x, x ∈ T j → |F j x - H x| ≤ ε) :
    ∃ G : Z → ℝ, LipschitzWith (L + 2 * ε / d) G ∧
      (∀ j x, x ∈ T j → G x = F j x) ∧
      ∀ x, |G x - H x| ≤ ε := by
  classical
  let S := {x : Z | ∃ j, x ∈ T j}
  let f : Z → ℝ := fun x => if hx : ∃ j, x ∈ T j then F hx.choose x else H x
  have hdR : (0 : ℝ) < d := hd
  have feq (j : ι) (x : Z) (hx : x ∈ T j) : f x = F j x := by
    have hex : ∃ k, x ∈ T k := ⟨j, hx⟩
    have hj : hex.choose = j := by
      by_contra hn
      have hh := hsep hex.choose j hn x hex.choose_spec x hx
      rw [dist_self] at hh
      linarith
    simp only [f, dite_eq_left hex, hj]
  let C : ℝ≥0 := L + 2 * ε / d
  have hLC : L ≤ C := le_add_of_nonneg_right (by positivity)
  have hLip : LipschitzOnWith C f S := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨j, hx⟩ y ⟨k, hy⟩
    rw [feq j x hx, feq k y hy]
    by_cases hjk : j = k
    · subst k
      simpa only [Real.dist_eq] using ((hF j).weaken hLC).dist_le_mul x hx y hy
    · have hdist := hsep j k hjk x hx y hy
      have hcross : |F j x - F k y| ≤ (L : ℝ) * dist x y + 2 * ε := by
        have hh : |H x - H y| ≤ (L : ℝ) * dist x y := by
          simpa only [Real.dist_eq] using hH.dist_le_mul x y
        have h1 := abs_sub_le (F j x) (H x) (F k y)
        have h2 := abs_sub_le (H x) (H y) (F k y)
        have h3 := hclose j x hx
        have h4 : |H y - F k y| ≤ ε := by
          simpa only [abs_sub_comm] using hclose k y hy
        linarith
      have hratio : 2 * (ε : ℝ) ≤ (2 * (ε : ℝ) / d) * dist x y := by
        calc
          2 * (ε : ℝ) = (2 * (ε : ℝ) / d) * d := (div_mul_cancel₀ _ hdR.ne').symm
          _ ≤ (2 * (ε : ℝ) / d) * dist x y := mul_le_mul_of_nonneg_left hdist (by positivity)
      change |F j x - F k y| ≤ ((L : ℝ) + 2 * ε / d) * dist x y
      nlinarith
  obtain ⟨f₀, hf₀, heq⟩ := hLip.extend_real
  let G : Z → ℝ := fun x => max (H x - ε) (min (H x + ε) (f₀ x))
  have hlower : LipschitzWith C (fun x => H x - ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using (hH.weaken hLC).dist_le_mul x y
  have hupper : LipschitzWith C (fun x => H x + ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using (hH.weaken hLC).dist_le_mul x y
  refine ⟨G, ?_, ?_, ?_⟩
  · simpa only [max_self] using hlower.max (hupper.min hf₀)
  · intro j x hx
    have hfval : f₀ x = F j x := (heq ⟨j, hx⟩).symm.trans (feq j x hx)
    have habs := abs_le.mp (hclose j x hx)
    dsimp only [G]
    rw [hfval, min_eq_right (by linarith : F j x ≤ H x + ε),
      max_eq_right (by linarith : H x - ε ≤ F j x)]
  · intro x
    apply abs_le.mpr
    have hlo : H x - ε ≤ G x := le_max_left _ _
    have hup : G x ≤ H x + ε := max_le (by linarith [ε.coe_nonneg]) (min_le_left _ _)
    constructor <;> linarith
