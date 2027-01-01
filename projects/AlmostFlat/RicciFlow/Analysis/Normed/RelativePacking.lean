/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Linarith

/-! # Packing vectors with separation relative to their lengths

The vectors may have arbitrarily different nonzero lengths. Their relative
separation forces uniformly separated directions, so Mathlib's existing
finite-dimensional packing bound applies after normalization and dilation.
-/

open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem normalized_separation_of_norm_le {x y : E} {δ : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖)
    (hsep : ‖y‖ - δ * ‖x‖ ≤ ‖x - y‖) :
    1 - δ ≤ ‖normalize x - normalize y‖ := by
  have heq : x - y = ‖x‖ • (normalize x - normalize y) +
      (‖x‖ - ‖y‖) • normalize y := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  have hupper : ‖x - y‖ ≤
      ‖x‖ * ‖normalize x - normalize y‖ + (‖y‖ - ‖x‖) := by
    calc
      _ ≤ ‖‖x‖ • (normalize x - normalize y)‖ +
          ‖(‖x‖ - ‖y‖) • normalize y‖ := by rw [heq]; exact norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
          Real.norm_of_nonpos (sub_nonpos.mpr hxy), norm_normalize hy]
        ring
  have hxpos := norm_pos_iff.mpr hx
  nlinarith

/-- Relative separation of two nonzero vectors gives absolute separation of
their directions, with no comparison assumption on their lengths. -/
theorem NormedSpace.norm_normalize_sub_normalize_ge {x y : E} {δ : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hsep : max (‖x‖ - δ * ‖y‖) (‖y‖ - δ * ‖x‖) ≤ ‖x - y‖) :
    1 - δ ≤ ‖normalize x - normalize y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact normalized_separation_of_norm_le hx hy hxy ((le_max_right _ _).trans hsep)
  · have hh := normalized_separation_of_norm_le hy hx hyx
      (show ‖x‖ - δ * ‖y‖ ≤ ‖y - x‖ by
        rw [norm_sub_rev]; exact (le_max_left _ _).trans hsep)
    simpa only [norm_sub_rev] using hh

/-- A family of nonzero vectors with relative separation error at most one
half has cardinality bounded solely by the dimension. The estimate reuses
the ordinary `1`-separated packing bound in the radius `2` ball. -/
theorem Finset.card_le_pow_finrank_of_relative_separation
    [FiniteDimensional ℝ E] {α : Type*} (s : Finset α) (f : α → E)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (hne : ∀ i ∈ s, f i ≠ 0)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      max (‖f i‖ - δ * ‖f j‖) (‖f j‖ - δ * ‖f i‖) ≤ ‖f i - f j‖) :
    s.card ≤ 5 ^ Module.finrank ℝ E := by
  classical
  let F : α → E := fun i => (2 : ℝ) • normalize (f i)
  have hnorm (i : α) (hi : i ∈ s) : ‖F i‖ = 2 := by
    simp only [F, norm_smul, Real.norm_ofNat, norm_normalize (hne i hi), mul_one]
  have hdist (i : α) (hi : i ∈ s) (j : α) (hj : j ∈ s) (hij : i ≠ j) :
      1 ≤ ‖F i - F j‖ := by
    have hh := norm_normalize_sub_normalize_ge (hne i hi) (hne j hj) (hsep i hi j hj hij)
    dsimp only [F]
    rw [← smul_sub, norm_smul, Real.norm_ofNat]
    linarith
  have hinj : Set.InjOn F (s : Set α) := by
    intro i hi j hj heq
    by_contra hneij
    have hh := hdist i hi j hj hneij
    rw [heq, sub_self, norm_zero] at hh
    norm_num at hh
  have hcard := Besicovitch.card_le_of_separated (s.image F) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (hnorm i hi).le) (by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hdist i hi j hj (fun hij => hxy (congrArg F hij)))
  rwa [Finset.card_image_of_injOn hinj] at hcard
