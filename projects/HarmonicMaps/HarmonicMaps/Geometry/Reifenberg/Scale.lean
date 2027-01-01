/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.PositiveScale

/-!
# Smooth Reifenberg scales on the unit ball

This specializes the general positive-scale construction to the book's
10-Lipschitz source scale and geometric scales 2·1000⁻ᵅ. It proves the
finite smoothed-scale properties in Chapter 6, equations
`e:reifenberg:r^alpha_x` and `e:reifenberg:subspace_alpha:r_x`, and returns
admissible original centers for the corrected extended-plane definition.
It does not construct the approximating submanifolds.
-/
open Set Metric
open scoped NNReal Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The book's finite smooth Reifenberg scales, with their actual source-domain
comparisons, exterior values, admissible centers, and stopping behavior. -/
theorem exists_reifenberg_scale_regularizations :
    ∃ C : ℝ≥0, ∀ a : E → ℝ, LipschitzOnWith 10 a (ball 0 1) →
      (∀ x ∈ ball (0 : E) 1, a x < 2) →
      ∃ σ : ℕ → E → ℝ, ∀ α,
        ContDiff ℝ ∞ (σ α) ∧
        (∀ x, σ α x ∈ Icc (2 * (1 / 1000 : ℝ) ^ (α + 1)) 2000) ∧
        (∀ x, ‖fderiv ℝ (σ α) x‖ ≤ (C : ℝ)) ∧
        (∀ x ∈ ball (0 : E) 1, σ α x ∈ Icc
          ((1 / 1000 : ℝ) * max (a x) (2 * (1 / 1000 : ℝ) ^ α))
          (1000 * max (a x) (2 * (1 / 1000 : ℝ) ^ α))) ∧
        (∀ x, x ∉ ball (0 : E) (3 / 2) → σ α x = 2000) ∧
        (∀ x ∈ ball (0 : E) (3 / 2),
          (1 / 1000 : ℝ) * infDist x (ball (0 : E) 1) < σ α x) ∧
        (∀ x, σ α x < 2000 → ∃ y ∈ ball (0 : E) 1,
          a y ≤ σ α x ∧ dist x y ≤ σ α x / 250) ∧
        (∀ x ∈ ball (0 : E) 1, a x ≤ 2 * (1 / 1000 : ℝ) ^ (α + 1) →
          σ α x = 2 * (1 / 1000 : ℝ) ^ (α + 1)) ∧
        (∀ x ∈ ball (0 : E) 1, 2000 * (1 / 1000 : ℝ) ^ α ≤ a x →
          σ (α + 1) x = σ α x) ∧
        (∀ x, σ (α + 1) x ≤ σ α x) ∧
        ∀ β ≤ α + 1, ∀ x ∈ ball (0 : E) 1, a x ≤ 2 * (1 / 1000 : ℝ) ^ β →
          σ α x ≤ 2 * (1 / 1000 : ℝ) ^ β := by
  obtain ⟨C, h⟩ := exists_smooth_positive_scale_sequence (E := E)
  refine ⟨C, ?_⟩
  intro a hL ha
  obtain ⟨σ, hσ⟩ := h (ball 0 1)
    ((isCompact_closedBall (0 : E) 1).totallyBounded.subset ball_subset_closedBall)
    a 10 hL 2 (by norm_num) ha
  refine ⟨fun α => σ (α + 1), ?_⟩
  intro α
  have hp : 0 < (1 / 1000 : ℝ) ^ α := by positivity
  have hpos (x : E) : 0 < σ (α + 1) x :=
    lt_of_lt_of_le (by positivity) ((hσ (α + 1)).2.1 x).1
  have hstep : 2 * (1 / 1000 : ℝ) ^ (α + 1) =
      (1 / 1000 : ℝ) * (2 * (1 / 1000 : ℝ) ^ α) := by rw [pow_succ]; ring
  refine ⟨(hσ (α + 1)).1, ?_, (hσ (α + 1)).2.2.1, ?_, ?_, ?_, ?_,
    (hσ (α + 1)).2.2.2.1, ?_, ?_, ?_⟩
  · intro x
    simpa only [show (1000 : ℝ) * 2 = 2000 by norm_num] using (hσ (α + 1)).2.1 x
  · intro x hx
    have hb := (hσ (α + 1)).2.2.2.2.1 x hx
    constructor
    · rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
      apply max_le
      · have hl := (le_max_left _ _).trans hb.1
        norm_num [div_eq_mul_inv] at hl
        linarith [hpos x]
      · rw [← hstep]
        exact (le_max_right _ _).trans hb.1
    · apply hb.2.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply max_le_max_left
      rw [hstep]
      nlinarith
  · intro x hx
    have hout : x ∉ ⋃ y ∈ ball (0 : E) 1, closedBall y ((2 : ℝ) / 250) := by
      intro hmem
      obtain ⟨y, hy⟩ := mem_iUnion.mp hmem
      obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy
      have hdist : dist x y ≤ (2 : ℝ) / 250 := hxy
      have hy0 : dist y 0 < 1 := hy
      have hx0 : (3 : ℝ) / 2 ≤ dist x 0 := not_lt.mp hx
      have ht := dist_triangle x y 0
      linarith
    simpa only [show (1000 : ℝ) * 2 = 2000 by norm_num] using
      (hσ (α + 1)).2.2.2.2.2.2.1 x hout
  · intro x hx
    have hd := (hσ (α + 1)).2.2.2.2.2.2.2.1 x
    have hnear : infDist x (ball (0 : E) 1) < 3 / 2 :=
      (infDist_le_dist_of_mem (mem_ball_self (by norm_num))).trans_lt hx
    norm_num only [show (1000 : ℝ) * 2 = 2000 by norm_num] at hd
    rw [min_eq_right (by linarith)] at hd
    linarith [hpos x]
  · intro x hx
    apply (hσ (α + 1)).2.2.2.2.2.1 x
    simpa only [show (1000 : ℝ) * 2 = 2000 by norm_num] using hx
  · intro x hx hax
    apply (hσ (α + 1)).2.2.2.2.2.2.2.2.1 x hx
    norm_num only [NNReal.coe_ofNat]
    rw [pow_succ, pow_succ]
    nlinarith
  · exact (hσ (α + 1)).2.2.2.2.2.2.2.2.2
  · intro β hβ x hx hax
    have hm : Antitone (fun n => σ n x) := antitone_nat_of_succ_le
      (fun n => (hσ n).2.2.2.2.2.2.2.2.2 x)
    exact (hm hβ).trans_eq ((hσ β).2.2.2.1 x hx hax)
