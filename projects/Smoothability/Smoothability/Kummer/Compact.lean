/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Hausdorff

/-! # Compactness of the actual simultaneously resolved torus quotient -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The smaller open neighbourhood inside each singular chart. -/
@[expose] def innerNeighbourhood (i : TorusFixedIndex) : Set TorusQuotient :=
  localTorusQuotientMap i '' {x | antipodalNorm x < 1 / 8}

theorem isOpen_innerNeighbourhood (i : TorusFixedIndex) : IsOpen (innerNeighbourhood i) :=
  isOpenMap_localTorusQuotientMap i _
    (isOpen_lt antipodalNorm.continuous continuous_const)

/-- The compact part of the original quotient outside the smaller neighbourhoods. -/
@[expose] def quotientExterior : Set TorusQuotient := (⋃ i, innerNeighbourhood i)ᶜ

theorem isCompact_quotientExterior : IsCompact quotientExterior :=
  (isOpen_iUnion isOpen_innerNeighbourhood).isClosed_compl.isCompact

theorem quotientExterior_subset_regular :
    quotientExterior ⊆ range freeTorusQuotientInclusion := by
  intro q hq
  rw [range_freeTorusQuotientInclusion]
  rintro ⟨i, rfl⟩
  apply hq
  apply mem_iUnion.mpr
  refine ⟨i, antipodalVertex, ?_, localTorusQuotientMap_vertex i⟩
  change antipodalNorm antipodalVertex < 1 / 8
  rw [antipodalNorm_vertex]
  norm_num

/-- The full compact core, including the exceptional sphere, in each resolution piece. -/
@[expose] def resolutionCore : Set resolutionBall :=
  {x | antipodalNorm (antipodalResolutionMap x.1) ≤ 1 / 8}

theorem isCompact_resolutionCore : IsCompact resolutionCore := by
  change IsCompact ((Subtype.val : resolutionBall → Resolution) ⁻¹'
    (antipodalResolutionMap ⁻¹' {q | antipodalNorm q ≤ 1 / 8}))
  apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (isProperMap_antipodalResolutionMap.isCompact_preimage (isCompact_antipodalClosedBall (1 / 8)))
  intro x hx
  refine ⟨⟨x, ?_⟩, rfl⟩
  change antipodalNorm (antipodalResolutionMap x) < 1 / 4
  change antipodalNorm (antipodalResolutionMap x) ≤ 1 / 8 at hx
  linarith

private theorem compact_cover :
    (univ : Set Surface) ⊆
      OpenGluing.left kummerGluing '' (freeTorusQuotientInclusion ⁻¹' quotientExterior) ∪
        ⋃ i : TorusFixedIndex,
          (fun p : resolutionBall => OpenGluing.right kummerGluing ⟨i, p⟩) '' resolutionCore := by
  intro x _
  have hx : x ∈ range (OpenGluing.left kummerGluing) ∪
      range (OpenGluing.right kummerGluing) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨⟨i, p⟩, rfl⟩
  · by_cases hz : freeTorusQuotientInclusion z ∈ quotientExterior
    · exact Or.inl ⟨z, hz, rfl⟩
    · have hin : freeTorusQuotientInclusion z ∈ ⋃ i, innerNeighbourhood i := by
        simpa only [quotientExterior, mem_compl_iff, not_not] using hz
      obtain ⟨i, q, hq, he⟩ := mem_iUnion.mp hin
      obtain ⟨p, hp⟩ := antipodalResolutionMap_surjective q
      change antipodalNorm q < 1 / 8 at hq
      have hb : p ∈ resolutionBall := by
        change antipodalNorm (antipodalResolutionMap p) < 1 / 4
        rw [hp]
        linarith
      have hc : (⟨p, hb⟩ : resolutionBall) ∈ resolutionCore := by
        change antipodalNorm (antipodalResolutionMap p) ≤ 1 / 8
        rw [hp]
        exact hq.le
      have hg : OpenGluing.left kummerGluing z =
          OpenGluing.right kummerGluing ⟨i, ⟨p, hb⟩⟩ := by
        apply left_eq_right_of_blowdown_eq
        change freeTorusQuotientInclusion z = localTorusQuotientMap i (antipodalResolutionMap p)
        rw [hp]
        exact he.symm
      exact Or.inr (mem_iUnion.mpr ⟨i, ⟨p, hb⟩, hc, hg.symm⟩)
  · by_cases hp : p ∈ resolutionCore
    · exact Or.inr (mem_iUnion.mpr ⟨i, p, hp, rfl⟩)
    · have hext : resolutionPiecesMap ⟨i, p⟩ ∈ quotientExterior := by
        change resolutionPiecesMap ⟨i, p⟩ ∉ ⋃ j, innerNeighbourhood j
        intro hin
        obtain ⟨j, q, hq, he⟩ := mem_iUnion.mp hin
        change antipodalNorm q < 1 / 8 at hq
        have hq' : antipodalNorm q < 1 / 4 := by linarith
        have h := (localTorusQuotientMap_eq_iff i j p.property hq').mp he.symm
        apply hp
        change antipodalNorm (antipodalResolutionMap p.1) ≤ 1 / 8
        rw [h.2]
        exact hq.le
      obtain ⟨z, hz⟩ := quotientExterior_subset_regular hext
      refine Or.inl ⟨z, ?_, left_eq_right_of_blowdown_eq z ⟨i, p⟩ hz⟩
      change freeTorusQuotientInclusion z ∈ quotientExterior
      rw [hz]
      exact hext

/-- The actual Kummer replacement is compact: a compact exterior in the regular
quotient and sixteen proper resolution cores cover the entire glued space. -/
instance surface_compactSpace : CompactSpace Surface := by
  have hE : IsCompact (freeTorusQuotientInclusion ⁻¹' quotientExterior) :=
    isOpenEmbedding_freeTorusQuotientInclusion.isEmbedding.isInducing.isCompact_preimage'
      isCompact_quotientExterior quotientExterior_subset_regular
  have hL := hE.image (OpenGluing.left kummerGluing).continuous
  have hR : IsCompact (⋃ i : TorusFixedIndex,
      (fun p : resolutionBall => OpenGluing.right kummerGluing ⟨i, p⟩) '' resolutionCore) :=
    isCompact_iUnion fun _ => isCompact_resolutionCore.image
      ((OpenGluing.right kummerGluing).continuous.comp continuous_sigmaMk)
  exact isCompact_univ_iff.mp ((hL.union hR).of_isClosed_subset isClosed_univ compact_cover)

end Smoothability.Kummer
