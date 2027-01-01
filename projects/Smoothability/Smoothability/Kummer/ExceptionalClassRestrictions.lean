/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalClasses
public import Smoothability.Topology.SupportedIntersection

/-! # The original global exceptional classes vanish off their own pieces -/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability.Kummer

local instance exceptionalClassRestrictionsLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

theorem resolutionPiece_not_mem_exceptionalSupport (i j : TorusFixedIndex) (hij : i ≠ j)
    (x : resolutionBall) : resolutionPieceInclusion j x ∉ exceptionalSupport i := by
  rintro ⟨y, _, hy⟩
  exact Set.disjoint_left.mp (resolutionPieceInclusion_ranges_pairwiseDisjoint hij)
    ⟨y, hy⟩ ⟨x, rfl⟩

theorem surfaceLeft_not_mem_exceptionalSupport (i : TorusFixedIndex) (x : FreeTorusQuotient) :
    OpenGluing.left kummerGluing x ∉ exceptionalSupport i := by
  rintro ⟨y, hy, he⟩
  have h : resolutionPieceInclusion i y ∈
      Set.range (OpenGluing.left kummerGluing) ∩ Set.range (resolutionPieceInclusion i) :=
    ⟨⟨x, he.symm⟩, ⟨y, rfl⟩⟩
  rw [range_surfaceLeft_inter_piece] at h
  obtain ⟨z, hz⟩ := h
  have hz' := (isOpenEmbedding_resolutionPieceInclusion i).injective hz
  exact hy (hz' ▸ z.property)

/-- Restriction of the integral exceptional class to every other resolution piece is zero. -/
theorem exceptionalIntegralClass_restrict_other (i j : TorusFixedIndex) (hij : i ≠ j) :
    singularModuleCohomologyMap ℤ 2 (resolutionPieceInclusion j)
      (exceptionalIntegralClass i) = 0 := by
  let f : TopCat.of resolutionBall ⟶ (exceptionalSupportPair i).snd :=
    TopCat.ofHom ⟨fun x => ⟨resolutionPieceInclusion j x,
      resolutionPiece_not_mem_exceptionalSupport i j hij x⟩,
      (resolutionPieceInclusion j).continuous.subtype_mk _⟩
  exact relativeCohomology_absolute_pullback_zero ℤ (exceptionalSupportPair i) 2 f
    (TopCat.ofHom (resolutionPieceInclusion j)) (by ext x; rfl) (exceptionalSupportedClass i)

/-- Restriction of every actual integral exceptional class to the regular piece is zero. -/
theorem exceptionalIntegralClass_restrict_regular (i : TorusFixedIndex) :
    singularModuleCohomologyMap ℤ 2 (OpenGluing.left kummerGluing)
      (exceptionalIntegralClass i) = 0 := by
  let f : TopCat.of FreeTorusQuotient ⟶ (exceptionalSupportPair i).snd :=
    TopCat.ofHom ⟨fun x => ⟨OpenGluing.left kummerGluing x,
      surfaceLeft_not_mem_exceptionalSupport i x⟩,
      (OpenGluing.left kummerGluing).continuous.subtype_mk _⟩
  exact relativeCohomology_absolute_pullback_zero ℤ (exceptionalSupportPair i) 2 f
    (TopCat.ofHom (OpenGluing.left kummerGluing)) (by ext x; rfl) (exceptionalSupportedClass i)

end Smoothability.Kummer
