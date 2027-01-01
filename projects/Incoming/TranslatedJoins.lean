/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import Mathlib

/-! # The cost of the two joins in a translated competitor

The line inequality is used only for pairs in the coordinate ball.
No curve outside this ball, or lower metric estimate, enters the proof.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MMPCheck.Projective

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Z]

/-- Apply the length estimate to three straight lines in the chart. The
two end pieces are paid for at the outgoing bound L. The middle piece
retains the actual velocity in the direction z minus y. -/
theorem translated_joins {a L : ℝ} (hl : 0 ≤ L) (b : E → Z) (g : E → E → ℝ)
    (lines : ∀ p ∈ ball (0 : E) a, ∀ q ∈ ball (0 : E) a,
      dist (b p) (b q) ≤ ∫ s in Icc (0 : ℝ) 1, √(g ((1 - s) • p + s • q) (q - p)))
    (cap : ∀ u ∈ ball (0 : E) a, ∀ v : E, g u v ≤ (L * ‖v‖) ^ 2)
    {y z w : E} (hy : y ∈ ball (0 : E) (a / 4)) (hz : z ∈ ball (0 : E) (a / 4))
    (hw : w ∈ ball (0 : E) (a / 4)) :
    dist (b y) (b z) ≤ 2 * L * ‖w‖ +
      ∫ s in Icc (0 : ℝ) 1, √(g ((1 - s) • y + s • z + w) (z - y)) := by
  have inside (u : E) (hu : u ∈ ball (0 : E) (a / 4)) :
      u ∈ ball (0 : E) a ∧ u + w ∈ ball (0 : E) a := by
    simp only [mem_ball, dist_zero_right] at hu hw ⊢
    exact ⟨by linarith [norm_nonneg u], (norm_add_le _ _).trans_lt
      (by linarith [norm_nonneg u])⟩
  have join (u : E) (hu : u ∈ ball (0 : E) (a / 4)) :
      dist (b u) (b (u + w)) ≤ L * ‖w‖ := by
    obtain ⟨hu₀, hu₁⟩ := inside u hu
    refine (lines _ hu₀ _ hu₁).trans ?_
    rw [add_sub_cancel_left]
    let σ := volume.restrict (Icc (0 : ℝ) 1)
    let : IsProbabilityMeasure σ :=
      ⟨by simp only [σ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one]⟩
    have h : ∀ᵐ s ∂σ, ‖√(g ((1 - s) • u + s • (u + w)) w)‖ ≤ L * ‖w‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, cap _
        ((convex_ball _ _) hu₀ hu₁ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)) w⟩
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    simpa only [integral_const, probReal_univ, one_smul] using
      norm_integral_le_of_norm_le (integrable_const (L * ‖w‖)) h
  have mid := lines _ (inside y hy).2 _ (inside z hz).2
  have shift (s : ℝ) : (1 - s) • (y + w) + s • (z + w) =
      (1 - s) • y + s • z + w := by
    rw [smul_add, smul_add, sub_smul, sub_smul, one_smul, one_smul]
    abel
  simp only [shift, add_sub_add_right_eq_sub] at mid
  have right := join z hz
  rw [dist_comm] at right
  linarith only [join y hy, right, mid, dist_triangle4 (b y) (b (y + w)) (b (z + w)) (b z)]

end MMPCheck.Projective
