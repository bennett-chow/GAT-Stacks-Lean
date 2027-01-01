import Continuation.KirbySiebenmannE8Intersection.Tube

/-! The intrinsic radial boundary of the actual compact O(−2) vertex block in its two charts. -/
noncomputable section
open Set Metric Topology
namespace Smoothability.EightPlumbing
open Kummer

/-- Native continuous radius in the first or second complex line-bundle chart. -/
def chartRadius (t : ℂ) : ℝ := max 1 (‖t‖ ^ 2)

theorem chartRadius_pos (t : ℂ) : 0 < chartRadius t := zero_lt_one.trans_le (le_max_left _ _)

private theorem between_norm (t : ℂ) : ‖t‖ ≤ chartRadius t := by
  by_cases h : ‖t‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · exact (show ‖t‖ ≤ ‖t‖ ^ 2 by nlinarith [le_of_not_ge h]).trans (le_max_right _ _)

theorem norm_blowdown_left (s t : ℂ) :
    ‖(resolutionMap (OpenGluing.left resolutionTransition (s, t))).val‖ =
      ‖s‖ * chartRadius t := by
  rw [resolutionMap_left]
  change max ‖s‖ (max ‖s * t‖ ‖s * t ^ 2‖) = ‖s‖ * chartRadius t
  rw [norm_mul, norm_mul, norm_pow]
  have h := mul_le_mul_of_nonneg_left (between_norm t) (norm_nonneg s)
  rw [chartRadius, mul_max_of_nonneg _ _ (norm_nonneg _), mul_one] at h ⊢
  exact le_antisymm (max_le (le_max_left _ _)
    (max_le h (le_max_right _ _))) (max_le (le_max_left _ _) ((le_max_right _ _).trans
      (le_max_right _ _)))

theorem norm_blowdown_right (s t : ℂ) :
    ‖(resolutionMap (OpenGluing.right resolutionTransition (s, t))).val‖ =
      ‖s‖ * chartRadius t := by
  calc
    _ = ‖(resolutionMap (OpenGluing.left resolutionTransition (s, t))).val‖ := by
      rw [resolutionMap_right, resolutionMap_left]
      change max ‖s * t ^ 2‖ (max ‖s * t‖ ‖s‖) = max ‖s‖ (max ‖s * t‖ ‖s * t ^ 2‖)
      ac_rfl
    _ = _ := norm_blowdown_left s t

/-- The vertex disk is exactly the sublevel of its true blowdown norm on the original resolution,
including the common unit-circle region where both closed hemisphere descriptions apply. -/
theorem mem_diskSet_iff_blowdown (x : Resolution) :
    x ∈ diskSet ↔ ‖(resolutionMap x).val‖ ≤ 1 := by
  have hbase (t : ℂ) (ht : ‖t‖ ≤ 1) : chartRadius t = 1 :=
    max_eq_left (pow_le_one₀ (norm_nonneg _) ht)
  constructor
  · rintro (⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ | ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩)
    · rw [norm_blowdown_left, hbase _ (mem_closedBall_zero_iff.mp ht), mul_one]
      exact mem_closedBall_zero_iff.mp hs
    · rw [norm_blowdown_right, hbase _ (mem_closedBall_zero_iff.mp ht), mul_one]
      exact mem_closedBall_zero_iff.mp hs
  · intro h
    rcases exists_resolution_chart_norm_le_one x with ⟨⟨s, t⟩, ht, rfl⟩ | ⟨⟨s, t⟩, ht, rfl⟩
    · rw [norm_blowdown_left, hbase t ht, mul_one] at h
      exact Or.inl ⟨(s, t), ⟨mem_closedBall_zero_iff.mpr h, mem_closedBall_zero_iff.mpr ht⟩, rfl⟩
    · rw [norm_blowdown_right, hbase t ht, mul_one] at h
      exact Or.inr ⟨(s, t), ⟨mem_closedBall_zero_iff.mpr h, mem_closedBall_zero_iff.mpr ht⟩, rfl⟩

end Smoothability.EightPlumbing
