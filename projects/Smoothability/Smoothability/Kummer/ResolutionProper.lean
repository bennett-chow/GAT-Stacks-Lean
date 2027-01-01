/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionFibres
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Properness of the quadratic-cone resolution map -/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.Kummer

/-- Every resolution point has a chart representative whose base coordinate
lies in the closed unit disc. Switching charts inverts that coordinate. -/
theorem exists_resolution_chart_norm_le_one (x : Resolution) :
    (∃ z : ℂ × ℂ, ‖z.2‖ ≤ 1 ∧ x = OpenGluing.left resolutionTransition z) ∨
    (∃ z : ℂ × ℂ, ‖z.2‖ ≤ 1 ∧ x = OpenGluing.right resolutionTransition z) := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · by_cases ht : ‖z.2‖ ≤ 1
    · exact Or.inl ⟨z, ht, rfl⟩
    · have hn : 1 < ‖z.2‖ := lt_of_not_ge ht
      have hz : z.2 ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hn)
      refine Or.inr ⟨(resolutionTransition ⟨z, hz⟩).1, ?_,
        OpenGluing.left_overlap resolutionTransition ⟨z, hz⟩⟩
      change ‖z.2⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hn.le
  · by_cases ht : ‖z.2‖ ≤ 1
    · exact Or.inr ⟨z, ht, rfl⟩
    · have hn : 1 < ‖z.2‖ := lt_of_not_ge ht
      have hz : z.2 ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hn)
      refine Or.inl ⟨(resolutionTransition.symm ⟨z, hz⟩).1, ?_, ?_⟩
      · change ‖z.2⁻¹‖ ≤ 1
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hn.le
      · simpa only [Homeomorph.apply_symm_apply] using
          (OpenGluing.left_overlap resolutionTransition (resolutionTransition.symm ⟨z, hz⟩)).symm

/-- Compact subsets of the cone have compact full preimages, including the
exceptional fibre. A bounded-base chart and the cone coordinates bound the fibre. -/
theorem isCompact_resolutionMap_preimage {K : Set QuadricCone} (hK : IsCompact K) :
    IsCompact (resolutionMap ⁻¹' K) := by
  obtain ⟨R, hR⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall
    (0 : ℂ × ℂ × ℂ)
  let B : Set (ℂ × ℂ) := closedBall 0 R ×ˢ closedBall 0 1
  have hB : IsCompact B := (isCompact_closedBall (0 : ℂ) R).prod
    (isCompact_closedBall (0 : ℂ) 1)
  have hc := (hB.image (OpenGluing.left resolutionTransition).continuous).union
    (hB.image (OpenGluing.right resolutionTransition).continuous)
  apply hc.of_isClosed_subset (hK.isClosed.preimage resolutionMap.continuous)
  intro x hx
  have hbound : ‖(resolutionMap x).1‖ ≤ R := by
    have h := hR (mem_image_of_mem Subtype.val hx)
    simpa only [mem_closedBall, dist_zero_right] using h
  rcases exists_resolution_chart_norm_le_one x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · left
    refine ⟨z, ?_, rfl⟩
    rw [resolutionMap_left] at hbound
    exact ⟨by simpa only [mem_closedBall, dist_zero_right, resolutionMapLeft,
      ContinuousMap.coe_mk] using
      (norm_fst_le (resolutionMapLeft z).1).trans hbound,
      by simpa only [mem_closedBall, dist_zero_right] using hz⟩
  · right
    refine ⟨z, ?_, rfl⟩
    rw [resolutionMap_right] at hbound
    exact ⟨by simpa only [mem_closedBall, dist_zero_right, resolutionMapRight,
      ContinuousMap.coe_mk] using
      ((norm_snd_le (resolutionMapRight z).1.2).trans
        (norm_snd_le (resolutionMapRight z).1)).trans hbound,
      by simpa only [mem_closedBall, dist_zero_right] using hz⟩

/-- The actual resolution map is proper. -/
theorem isProperMap_resolutionMap : IsProperMap resolutionMap :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨resolutionMap.continuous, fun _ hK => isCompact_resolutionMap_preimage hK⟩

/-- The actual exceptional fibre is compact. -/
theorem isCompact_exceptionalFibre : IsCompact (resolutionMap ⁻¹' {coneVertex}) :=
  isCompact_resolutionMap_preimage isCompact_singleton

end Smoothability.Kummer
