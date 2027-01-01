/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalThomNormalization
public import Smoothability.Kummer.CoverSets
public import Smoothability.Topology.OpenEmbeddingSupportExcision

/-! # Actual integral exceptional classes on the original Kummer surface -/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability.Kummer

local instance exceptionalClassesLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The closed support of the actual exceptional class. -/
@[expose] def exceptionalSupport (i : TorusFixedIndex) : Set Surface :=
  resolutionPieceInclusion i '' (resolutionBallRegular : Set resolutionBall)ᶜ

/-- This support is precisely the original embedded exceptional sphere. -/
theorem exceptionalSupport_eq_range (i : TorusFixedIndex) :
    exceptionalSupport i = Set.range (exceptionalInclusion i) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : resolutionMap x.val = coneVertex := by
      change ¬ resolutionMap x.val ≠ coneVertex at hx
      exact not_ne_iff.mp hx
    exact ⟨⟨x.val, hx'⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨exceptionalBallInclusion x, ?_, rfl⟩
    change ¬ resolutionMap x.val ≠ coneVertex
    exact fun h => h x.property

theorem isClosed_exceptionalSupport (i : TorusFixedIndex) : IsClosed (exceptionalSupport i) := by
  rw [exceptionalSupport_eq_range]
  exact (isClosedEmbedding_exceptionalInclusion i).isClosed_range

/-- The actual surface relative to the complement of one exceptional sphere. -/
@[expose] def exceptionalSupportPair (i : TorusFixedIndex) : TopPair :=
  TopPair.ofSubset (X := TopCat.of Surface) (exceptionalSupport i)ᶜ

/-- The original bounded resolution inclusion, as a map of supported pairs. -/
@[expose] def exceptionalSupportExcision (i : TorusFixedIndex) :
    resolutionLocalPair ⟶ exceptionalSupportPair i :=
  openEmbeddingSupportPairMap (resolutionPieceInclusion i)
    (isOpenEmbedding_resolutionPieceInclusion i).injective resolutionBallRegular

theorem exceptionalSupportExcision_fst (i : TorusFixedIndex) :
    TopPair.Hom.fst (exceptionalSupportExcision i) =
      TopCat.ofHom (resolutionPieceInclusion i) :=
  openEmbeddingSupportPairMap_fst _ _ _

instance exceptionalSupportExcision_homology_isIso (k : Type) [CommRing k]
    (i : TorusFixedIndex) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (exceptionalSupportExcision i) (ModuleCat.of k k) n) :=
  openEmbeddingSupportPairMap_homology_isIso (ModuleCat.of k k) _
    (isOpenEmbedding_resolutionPieceInclusion i) _ (isClosed_exceptionalSupport i) n

instance exceptionalSupportExcision_cohomology_isIso (k : Type) [CommRing k]
    (i : TorusFixedIndex) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (exceptionalSupportExcision i) n) :=
  openEmbeddingSupportPairMap_cohomology_isIso (ModuleCat.of k k) (ModuleCat.of k k) _
    (isOpenEmbedding_resolutionPieceInclusion i) _ (isClosed_exceptionalSupport i) n

/-- Extend the original integral Thom class by actual excision. -/
@[expose] def exceptionalSupportedClass (i : TorusFixedIndex) :
    (exceptionalSupportPair i).singularCohomology Rℤ ℤ Rℤ 2 :=
  (asIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ)
    (exceptionalSupportExcision i) 2)).inv resolutionBallThomClass

theorem exceptionalSupportedClass_restrict (i : TorusFixedIndex) :
    TopPair.singularCohomologyMap (exceptionalSupportExcision i) 2
      (exceptionalSupportedClass i) = resolutionBallThomClass :=
  (asIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ)
    (exceptionalSupportExcision i) 2)).toLinearEquiv.apply_symm_apply _

/-- The actual global integral cohomology class of the exceptional sphere. -/
@[expose] def exceptionalIntegralClass (i : TorusFixedIndex) :
    singularModuleCohomology ℤ 2 Surface :=
  (exceptionalSupportPair i).singularCohomologyπ Rℤ ℤ Rℤ 2 (exceptionalSupportedClass i)

/-- Its restriction to the original resolution piece is minus twice the base generator. -/
theorem exceptionalIntegralClass_restrict (i : TorusFixedIndex) :
    singularModuleCohomologyMap ℤ 2 (resolutionPieceInclusion i) (exceptionalIntegralClass i) =
      (-2 : ℤ) • resolutionBallCohomologyGenerator := by
  have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := Rℤ) (k := ℤ) (M := Rℤ) (exceptionalSupportExcision i) 2)
      (exceptionalSupportedClass i)
  rw [exceptionalSupportExcision_fst] at h
  change singularModuleCohomologyMap ℤ 2 (resolutionPieceInclusion i) (exceptionalIntegralClass i) =
    resolutionLocalPair.singularCohomologyπ Rℤ ℤ Rℤ 2
      (TopPair.singularCohomologyMap (exceptionalSupportExcision i) 2
        (exceptionalSupportedClass i)) at h
  rw [exceptionalSupportedClass_restrict, resolutionBallThomClass_absolute] at h
  exact h

end Smoothability.Kummer
