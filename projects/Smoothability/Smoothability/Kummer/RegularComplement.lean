/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Topology

/-! # The actual regular complement and exceptional fibres of the global blowdown -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

theorem range_surfaceRegularInclusion :
    range (OpenGluing.left kummerGluing) =
      {x : Surface | blowdown x ∉ range torusSingularPoint} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    simpa only [mem_ofPred_eq, blowdown_left] using freeTorusQuotientInclusion_not_singular z
  · intro hx
    have hcover : x ∈ range (OpenGluing.left kummerGluing) ∪
        range (OpenGluing.right kummerGluing) := by
      rw [OpenGluing.range_left_union_range_right]
      trivial
    rcases hcover with h | ⟨y, rfl⟩
    · exact h
    · have hy : resolutionPiecesMap y ∉ range torusSingularPoint := by
        simpa only [mem_ofPred_eq, blowdown_right] using hx
      let z := freeTorusQuotientHomeomorph.symm ⟨resolutionPiecesMap y, hy⟩
      have hz : freeTorusQuotientInclusion z = resolutionPiecesMap y :=
        congrArg Subtype.val (freeTorusQuotientHomeomorph.apply_symm_apply _)
      exact ⟨z, left_eq_right_of_blowdown_eq z y hz⟩

/-- The regular complement in the actual glued surface is precisely the original
free torus quotient, with its original topology. -/
@[expose] def surfaceRegularHomeomorph :
    FreeTorusQuotient ≃ₜ {x : Surface // blowdown x ∉ range torusSingularPoint} :=
  (OpenGluing.leftHomeomorph kummerGluing).trans
    (Homeomorph.setCongr range_surfaceRegularInclusion)

@[simp]
theorem surfaceRegularHomeomorph_apply (x : FreeTorusQuotient) :
    (surfaceRegularHomeomorph x).1 = OpenGluing.left kummerGluing x := rfl

/-- Away from its sixteen actual exceptional fibres, the global blowdown is a
homeomorphism onto the regular part of the original torus quotient. -/
@[expose] def blowdownRegularHomeomorph :
    {x : Surface // blowdown x ∉ range torusSingularPoint} ≃ₜ
      ↥((range torusSingularPoint)ᶜ) :=
  surfaceRegularHomeomorph.symm.trans freeTorusQuotientHomeomorph

@[simp]
theorem blowdownRegularHomeomorph_apply
    (x : {x : Surface // blowdown x ∉ range torusSingularPoint}) :
    (blowdownRegularHomeomorph x).1 = blowdown x.1 := by
  obtain ⟨y, rfl⟩ := surfaceRegularHomeomorph.surjective x
  change (freeTorusQuotientHomeomorph
    (surfaceRegularHomeomorph.symm (surfaceRegularHomeomorph y))).1 = _
  rw [surfaceRegularHomeomorph.symm_apply_apply]
  exact (blowdown_left y).symm

/-- Every point of the original quotient has a preimage in the actual resolution. -/
theorem blowdown_surjective : Function.Surjective blowdown := by
  intro q
  classical
  by_cases hq : q ∈ range torusSingularPoint
  · obtain ⟨i, rfl⟩ := hq
    let x : ExceptionalFibre := ⟨OpenGluing.left resolutionTransition (0, 0), by simp⟩
    exact ⟨exceptionalInclusion i x, blowdown_exceptionalInclusion i x⟩
  · let x := freeTorusQuotientHomeomorph.symm ⟨q, hq⟩
    refine ⟨OpenGluing.left kummerGluing x, ?_⟩
    rw [blowdown_left]
    exact congrArg Subtype.val (freeTorusQuotientHomeomorph.apply_symm_apply _)

/-- Distinct exceptional curves are disjoint as subsets of the actual surface. -/
theorem exceptionalInclusion_ranges_disjoint {i j : TorusFixedIndex} (hij : i ≠ j) :
    Disjoint (range (exceptionalInclusion i)) (range (exceptionalInclusion j)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  apply hij
  apply torusSingularPoint_injective
  have h := congrArg blowdown hy
  simpa only [blowdown_exceptionalInclusion] using h.symm

end Smoothability.Kummer
