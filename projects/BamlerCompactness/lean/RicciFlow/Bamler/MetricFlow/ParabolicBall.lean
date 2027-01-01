/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import Mathlib.Tactic.Linarith.NNRealPreprocessor
/-! # P-star parabolic balls and their containment estimates
Bamler journal Definitions 3.27–3.28 and Proposition 3.29.
The formulas extend to radius zero; the source's positive-radius statements follow.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal NNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The two-sided P-star parabolic ball with equal squared time radii. -/
noncomputable def parabolicBall (F : MetricFlow.{u} I) (x : F.SpaceTime)
    (r : ℝ≥0) (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) : Set F.SpaceTime :=
  F.parabolicNeighborhood x r (r ^ 2) (r ^ 2) hb
/-- Nested parabolic balls satisfy the sum-of-radii containment. -/
theorem parabolicBall_subset_of_mem (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r₁ r₂ : ℝ≥0) (hb₁ : (x₁.time : ℝ) - (r₁ ^ 2 : ℝ≥0) ∈ I)
    (hb₂ : (x₂.time : ℝ) - (r₂ ^ 2 : ℝ≥0) ∈ I)
    (hb : (x₂.time : ℝ) - ((r₁ + r₂) ^ 2 : ℝ≥0) ∈ I)
    (h12 : x₁ ∈ parabolicBall F x₂ r₂ hb₂) :
    parabolicBall F x₁ r₁ hb₁ ⊆ parabolicBall F x₂ (r₁ + r₂) hb := by
  have hsq : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₁ from bot_le) (show 0 ≤ r₂ from bot_le)]
  exact F.parabolicNeighborhood_subset_of_mem_of_le x₁ x₂
    r₁ r₂ (r₁ ^ 2) (r₂ ^ 2) (r₁ ^ 2) (r₂ ^ 2) (r₁ + r₂) ((r₁ + r₂) ^ 2) ((r₁ + r₂) ^ 2)
    le_rfl hsq hsq hb₁ hb₂ hb h12
/-- Overlapping parabolic balls satisfy the source's two-times-first-radius bound. -/
theorem parabolicBall_subset_of_overlap (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r₁ r₂ : ℝ≥0) (hb₁ : (x₁.time : ℝ) - (r₁ ^ 2 : ℝ≥0) ∈ I)
    (hb₂ : (x₂.time : ℝ) - (r₂ ^ 2 : ℝ≥0) ∈ I)
    (hb : (x₂.time : ℝ) - ((2 * r₁ + r₂) ^ 2 : ℝ≥0) ∈ I)
    (hinter : (parabolicBall F x₁ r₁ hb₁ ∩ parabolicBall F x₂ r₂ hb₂).Nonempty) :
    parabolicBall F x₁ r₁ hb₁ ⊆ parabolicBall F x₂ (2 * r₁ + r₂) hb := by
  have hsq : r₁ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₁ from bot_le) (show 0 ≤ r₂ from bot_le)]
  exact parabolicNeighborhood_subset_of_overlap_of_le
      F x₁ x₂ r₁ r₂ (r₁ ^ 2) (r₂ ^ 2) (r₁ ^ 2) (r₂ ^ 2)
    (2 * r₁ + r₂) ((2 * r₁ + r₂) ^ 2) ((2 * r₁ + r₂) ^ 2) le_rfl hsq hsq hb₁ hb₂ hb hinter
/-- Parabolic ball membership reverses with the factor square root of two. -/
theorem mem_parabolicBall_reverse (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r : ℝ≥0) (hb₀ : (x₂.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (hb : (x₁.time : ℝ) - ((NNReal.sqrt 2 * r) ^ 2 : ℝ≥0) ∈ I)
    (h12 : x₁ ∈ parabolicBall F x₂ r hb₀) :
    x₂ ∈ parabolicBall F x₁ (NNReal.sqrt 2 * r) hb := by
  have hs : (NNReal.sqrt 2) ^ 2 = (2 : ℝ≥0) := NNReal.sq_sqrt 2
  have h1 : 1 ≤ NNReal.sqrt 2 := by
    nlinarith [show 0 ≤ NNReal.sqrt 2 from bot_le]
  have hA : r ≤ NNReal.sqrt 2 * r := by nlinarith
  have hm : r ^ 2 + r ^ 2 ≤ (NNReal.sqrt 2 * r) ^ 2 := by rw [mul_pow,hs,two_mul]
  have hp : r ^ 2 ≤ (NNReal.sqrt 2 * r) ^ 2 :=
    (le_add_of_nonneg_right (show 0 ≤ r ^ 2 from bot_le)).trans hm
  exact F.mem_parabolicNeighborhood_reverse_of_le x₁ x₂
    r (r ^ 2) (r ^ 2) (NNReal.sqrt 2 * r) ((NNReal.sqrt 2 * r) ^ 2) ((NNReal.sqrt 2 * r) ^ 2)
    hA hm hp hb₀ hb h12
/-- A parabolic ball containing a center lies in its doubled-radius ball. -/
theorem parabolicBall_subset_reverse (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r : ℝ≥0) (hb₀ : (x₂.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (hb : (x₁.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ I)
    (h12 : x₁ ∈ parabolicBall F x₂ r hb₀) :
    parabolicBall F x₂ r hb₀ ⊆ parabolicBall F x₁ (2 * r) hb := by
  have hm : r ^ 2 + r ^ 2 ≤ (2 * r) ^ 2 := by nlinarith
  exact F.parabolicNeighborhood_subset_reverse_of_le x₁ x₂
    r (r ^ 2) (r ^ 2) (2 * r) ((2 * r) ^ 2) ((2 * r) ^ 2) le_rfl hm hm hb₀ hb h12
/-- The forward P-star parabolic ball, based at the center time. -/
noncomputable def parabolicForwardBall (F : MetricFlow.{u} I) (x : F.SpaceTime) (r : ℝ≥0) :
    Set F.SpaceTime := F.parabolicNeighborhood x r 0 (r ^ 2) (by simp)
/-- The backward P-star parabolic ball, based one squared radius before the center. -/
noncomputable def parabolicBackwardBall (F : MetricFlow.{u} I) (x : F.SpaceTime) (r : ℝ≥0)
    (hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    Set F.SpaceTime := F.parabolicNeighborhood x r (r ^ 2) 0 hb
/-- Forward parabolic balls satisfy the sum-of-radii containment. -/
theorem parabolicForwardBall_subset_of_mem (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r₁ r₂ : ℝ≥0) (h12 : x₁ ∈ parabolicForwardBall F x₂ r₂) :
    parabolicForwardBall F x₁ r₁ ⊆ parabolicForwardBall F x₂ (r₁ + r₂) := by
  have hsq : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₁ from bot_le) (show 0 ≤ r₂ from bot_le)]
  exact F.parabolicNeighborhood_subset_of_mem_of_le x₁ x₂
    r₁ r₂ 0 0 (r₁ ^ 2) (r₂ ^ 2) (r₁ + r₂) 0 ((r₁ + r₂) ^ 2)
    le_rfl (by simp) hsq (by simp) (by simp) (by simp) h12
/-- Backward parabolic balls satisfy the sum-of-radii containment. -/
theorem parabolicBackwardBall_subset_of_mem (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r₁ r₂ : ℝ≥0) (hb₁ : (x₁.time : ℝ) - (r₁ ^ 2 : ℝ≥0) ∈ I)
    (hb₂ : (x₂.time : ℝ) - (r₂ ^ 2 : ℝ≥0) ∈ I)
    (hb : (x₂.time : ℝ) - ((r₁ + r₂) ^ 2 : ℝ≥0) ∈ I)
    (h12 : x₁ ∈ parabolicBackwardBall F x₂ r₂ hb₂) :
    parabolicBackwardBall F x₁ r₁ hb₁ ⊆ parabolicBackwardBall F x₂ (r₁ + r₂) hb := by
  have hsq : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₁ from bot_le) (show 0 ≤ r₂ from bot_le)]
  exact F.parabolicNeighborhood_subset_of_mem_of_le x₁ x₂
    r₁ r₂ (r₁ ^ 2) (r₂ ^ 2) 0 0 (r₁ + r₂) ((r₁ + r₂) ^ 2) 0
    le_rfl hsq (by simp) hb₁ hb₂ hb h12
/-- Forward overlapping balls have the source containment when the first center is later. -/
theorem parabolicForwardBall_subset_of_overlap (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r₁ r₂ : ℝ≥0) (ht : x₂.time ≤ x₁.time)
    (hinter : (parabolicForwardBall F x₁ r₁ ∩ parabolicForwardBall F x₂ r₂).Nonempty) :
    parabolicForwardBall F x₁ r₁ ⊆ parabolicForwardBall F x₂ (2 * r₁ + r₂) := by
  have hcopy := hinter
  obtain ⟨z,⟨hzl,_,_⟩,⟨_,hzu,_⟩⟩ := hcopy
  have hsq : (r₁ : ℝ) ^ 2 + (r₂ : ℝ) ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg r₁.coe_nonneg r₂.coe_nonneg]
  refine parabolicNeighborhood_subset_of_overlap_of_time_bounds F x₁ x₂ r₁ r₂ 0 0 (r₁ ^ 2) (r₂ ^ 2)
    (2 * r₁ + r₂) 0 ((2 * r₁ + r₂) ^ 2) le_rfl le_rfl ?_ ?_ (by simp) (by simp) (by simp) hinter
  · simpa using ht
  · change (x₁.time : ℝ) - (0 : ℝ≥0) ≤ z.time at hzl
    simp only [NNReal.coe_zero,sub_zero] at hzl
    simp only [NNReal.coe_pow] at hzu ⊢
    push_cast
    linarith
/-- Backward overlapping balls have the source containment when the first center is earlier. -/
theorem parabolicBackwardBall_subset_of_overlap (F : MetricFlow.{u} I) (x₁ x₂ : F.SpaceTime)
    (r₁ r₂ : ℝ≥0) (ht : x₁.time ≤ x₂.time)
    (hb₁ : (x₁.time : ℝ) - (r₁ ^ 2 : ℝ≥0) ∈ I)
    (hb₂ : (x₂.time : ℝ) - (r₂ ^ 2 : ℝ≥0) ∈ I)
    (hb : (x₂.time : ℝ) - ((2 * r₁ + r₂) ^ 2 : ℝ≥0) ∈ I)
    (hinter : (parabolicBackwardBall F x₁ r₁ hb₁ ∩ parabolicBackwardBall F x₂ r₂ hb₂).Nonempty) :
    parabolicBackwardBall F x₁ r₁ hb₁ ⊆ parabolicBackwardBall F x₂ (2 * r₁ + r₂) hb := by
  have hcopy := hinter
  obtain ⟨z,⟨_,hzu,_⟩,⟨hzl,_,_⟩⟩ := hcopy
  have hsq : (r₁ : ℝ) ^ 2 + (r₂ : ℝ) ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg r₁.coe_nonneg r₂.coe_nonneg]
  have hm : r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₁ from bot_le) (show 0 ≤ r₂ from bot_le)]
  refine parabolicNeighborhood_subset_of_overlap_of_time_bounds F x₁ x₂ r₁ r₂ (r₁ ^ 2) (r₂ ^ 2) 0 0
    (2 * r₁ + r₂) ((2 * r₁ + r₂) ^ 2) 0 le_rfl hm ?_ ?_ hb₁ hb₂ hb hinter
  · change (x₂.time : ℝ) - (r₂ ^ 2 : ℝ≥0) ≤ z.time at hzl
    simp only [NNReal.coe_zero,add_zero] at hzu
    simp only [NNReal.coe_pow] at hzl ⊢
    push_cast
    linarith
  · simpa using ht
end Bamler.MetricFlow
