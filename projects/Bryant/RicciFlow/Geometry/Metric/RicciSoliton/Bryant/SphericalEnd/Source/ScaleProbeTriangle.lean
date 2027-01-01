/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # A forbidden three-distance pattern on a bounded-link product with a line

If `diam(link) ≤ D`, two points of distance above `5D/4` differ axially
by more than `3D/4`. Three ordered axial coordinates cannot have all
their pairwise differences in `(3D/4,3D/2)`. All nontrivial spherical
space form links satisfy the same diameter bound.
-/
open Set Filter
open scoped NNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
abbrev Triple (X : Type*) := X × X × X

/-- The three pair distances of an ordered triple, with a common multiplier. -/
def tripleDistances {X : Type*} [PseudoMetricSpace X] (c : ℝ) (z : Triple X) : Triple ℝ :=
  (c * dist z.1 z.2.1, c * dist z.2.1 z.2.2, c * dist z.1 z.2.2)

/-- A triangular bump supported on `[5D/4,3D/2]`. -/
def distanceWindow (D t : ℝ) : ℝ := max 0 (min (t - 5 * D / 4) (3 * D / 2 - t))

theorem distanceWindow_pos_iff (D t : ℝ) :
    0 < distanceWindow D t ↔ t ∈ Ioo (5 * D / 4) (3 * D / 2) := by
  simp [distanceWindow, lt_min_iff, sub_pos, mem_Ioo]

private theorem lipschitzWith_distanceWindow (D : ℝ) : LipschitzWith 1 (distanceWindow D) := by
  have h₁ : LipschitzWith 1 (fun t : ℝ => t - 5 * D / 4) := by
    apply LipschitzWith.of_dist_le_mul; intro x y; simp [Real.dist_eq]
  have h₂ : LipschitzWith 1 (fun t : ℝ => 3 * D / 2 - t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (3 * D / 2 - x) - (3 * D / 2 - y) = -(x - y) by ring, abs_neg]
  unfold distanceWindow
  simpa only [max_self] using (h₁.min h₂).const_max 0

private def windowMin (D : ℝ) (z : Triple ℝ) :=
  min (distanceWindow D z.1) (min (distanceWindow D z.2.1) (distanceWindow D z.2.2))

private theorem lipschitzWith_windowMin (D : ℝ) : LipschitzWith 1 (windowMin D) := by
  have h := lipschitzWith_distanceWindow D
  have h₁ : LipschitzWith 1 (fun z : Triple ℝ => distanceWindow D z.1) := by
    simpa only [one_mul, mul_one, Function.comp_def] using h.comp LipschitzWith.prod_fst
  have h₂ : LipschitzWith 1 (fun z : Triple ℝ => distanceWindow D z.2.1) := by
    simpa only [one_mul, mul_one, Function.comp_def] using
      h.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)
  have h₃ : LipschitzWith 1 (fun z : Triple ℝ => distanceWindow D z.2.2) := by
    simpa only [one_mul, mul_one, Function.comp_def] using
      h.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)
  unfold windowMin
  simpa only [max_self] using h₁.min (h₂.min h₃)

/-- A single nonnegative bounded Lipschitz function of the three distances,
positive exactly for triples whose three distances are in the prescribed window. -/
def triangleWindowTest (D : ℝ≥0) : Triple ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (lipschitzWith_windowMin D).continuous D
    (fun z => by
      have hn (t : ℝ) : 0 ≤ distanceWindow D t := le_max_left ..
      change |min (distanceWindow D z.1)
        (min (distanceWindow D z.2.1) (distanceWindow D z.2.2))| ≤ _
      rw [abs_of_nonneg (le_min (hn _) (le_min (hn _) (hn _)))]
      apply (min_le_left ..).trans
      apply max_le D.coe_nonneg
      by_cases h : z.1 ≤ 9 * (D : ℝ) / 4
      · exact (min_le_left ..).trans (by linarith)
      · exact (min_le_right ..).trans (by linarith [D.coe_nonneg]))

theorem lipschitzWith_triangleWindowTest (D : ℝ≥0) : LipschitzWith 1 (triangleWindowTest D) :=
  lipschitzWith_windowMin D

theorem triangleWindowTest_nonneg (D : ℝ≥0) (z : Triple ℝ) : 0 ≤ triangleWindowTest D z :=
  le_min (le_max_left ..) (le_min (le_max_left ..) (le_max_left ..))

theorem triangleWindowTest_pos_iff (D : ℝ≥0) (z : Triple ℝ) :
    0 < triangleWindowTest D z ↔
      z.1 ∈ Ioo (5 * (D : ℝ) / 4) (3 * (D : ℝ) / 2) ∧
      z.2.1 ∈ Ioo (5 * (D : ℝ) / 4) (3 * (D : ℝ) / 2) ∧
      z.2.2 ∈ Ioo (5 * (D : ℝ) / 4) (3 * (D : ℝ) / 2) := by
  change 0 < min _ (min _ _) ↔ _
  simp only [lt_min_iff, distanceWindow_pos_iff]

private theorem no_three_axial_gaps {x y z k : ℝ}
    (hxy : k < |x - y| ∧ |x - y| < 2 * k) (hyz : k < |y - z| ∧ |y - z| < 2 * k)
    (hxz : k < |x - z| ∧ |x - z| < 2 * k) : False := by
  rcases le_total x y with h₁ | h₁ <;> rcases le_total y z with h₂ | h₂ <;>
    rcases le_total x z with h₃ | h₃ <;>
    simp_all only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos] <;> linarith

/-- Uniform exclusion in any metric space with an axial coordinate
satisfying the intrinsic product distance inequalities. No measure or
particular finite group appears in this geometric step. -/
theorem triangleWindowTest_zero_of_scaled_bounded_link {X : Type*} [MetricSpace X]
    (D : ℝ≥0) (c : ℝ) (axis : X → ℝ) (hlow : ∀ x y, |axis x - axis y| ≤ c * dist x y)
    (hhigh : ∀ x y, (c * dist x y) ^ 2 ≤ (D : ℝ) ^ 2 + (axis x - axis y) ^ 2) (z : Triple X) :
    triangleWindowTest D (tripleDistances c z) = 0 := by
  apply le_antisymm _ (triangleWindowTest_nonneg ..)
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := (triangleWindowTest_pos_iff ..).mp h
  simp only [tripleDistances] at h₁ h₂ h₃
  have hgap (x y : X) (h : c * dist x y ∈ Ioo (5 * (D : ℝ) / 4) (3 * (D : ℝ) / 2)) :
      3 * (D : ℝ) / 4 < |axis x - axis y| ∧ |axis x - axis y| < 2 * (3 * (D : ℝ) / 4) := by
    constructor
    · by_contra! hn
      have hsq := sq_le_sq' (by linarith [abs_nonneg (axis x - axis y), D.coe_nonneg] :
        -(3 * (D : ℝ) / 4) ≤ |axis x - axis y|) hn
      rw [sq_abs] at hsq
      nlinarith [hhigh x y, mul_pos (sub_pos.mpr h.1) (show 0 < c * dist x y + 5 * (D : ℝ) / 4 by
        linarith [h.1, D.coe_nonneg])]
    · linarith [hlow x y, h.2]
  exact no_three_axial_gaps (hgap _ _ h₁) (hgap _ _ h₂) (hgap _ _ h₃)

/-- Unscaled metric version of the axial exclusion. -/
theorem triangleWindowTest_zero_of_bounded_link {X : Type*} [MetricSpace X]
    (D : ℝ≥0) (axis : X → ℝ) (hlow : ∀ x y, |axis x - axis y| ≤ dist x y)
    (hhigh : ∀ x y, dist x y ^ 2 ≤ (D : ℝ) ^ 2 + (axis x - axis y) ^ 2) (z : Triple X) :
    triangleWindowTest D (tripleDistances 1 z) = 0 := by
  apply triangleWindowTest_zero_of_scaled_bounded_link D 1 axis <;> simpa

end
end BryantBlueprint.SphericalEnd
