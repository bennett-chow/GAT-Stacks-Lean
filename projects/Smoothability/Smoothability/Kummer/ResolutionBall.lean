/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusSingularCharts

/-! # The actual bounded resolution and its punctured attachment domain -/

public section
noncomputable section

open Set Topology TopologicalSpace

namespace Smoothability.Kummer

/-- The full resolution above the quarter-unit antipodal quotient ball. -/
@[expose] def resolutionBall : Opens Resolution :=
  ⟨{x | antipodalNorm (antipodalResolutionMap x) < 1 / 4},
    isOpen_lt (antipodalNorm.continuous.comp antipodalResolutionMap.continuous) continuous_const⟩

/-- The actual blowdown restricted to the bounded resolution. -/
@[expose] def resolutionBallMap : C(resolutionBall, SingularModelBall) where
  toFun x := ⟨antipodalResolutionMap x.1, x.property⟩
  continuous_toFun := by fun_prop

/-- The open complement of the exceptional fibre inside the bounded resolution. -/
@[expose] def resolutionBallRegular : Opens resolutionBall :=
  ⟨{x | resolutionMap x.1 ≠ coneVertex},
    isOpen_ne.preimage (resolutionMap.continuous.comp continuous_subtype_val)⟩

/-- The punctured singular model ball with its original subspace topology. -/
@[expose] def singularModelRegular : Opens SingularModelBall :=
  ⟨{x | x.1 ≠ antipodalVertex}, isOpen_ne.preimage continuous_subtype_val⟩

/-- Restricting the actual blowdown homeomorphism gives the attachment domain
homeomorphism, with all radius and exceptional-fibre conditions retained. -/
@[expose] def resolutionBallRegularHomeomorph : resolutionBallRegular ≃ₜ singularModelRegular where
  toFun x :=
    let p : ResolutionOffExceptional := ⟨x.1.1, x.property⟩
    ⟨⟨(antipodalResolutionRegularHomeomorph p).1,
      by
        change antipodalNorm ((antipodalResolutionRegularHomeomorph p).1) < 1 / 4
        rw [antipodalResolutionRegularHomeomorph_apply]
        exact x.1.property⟩,
      (antipodalResolutionRegularHomeomorph p).property⟩
  invFun q :=
    let p : RegularAntipodalQuotient := ⟨q.1.1, q.property⟩
    let x := antipodalResolutionRegularHomeomorph.symm p
    ⟨⟨x.1, by
      have he := congrArg Subtype.val (antipodalResolutionRegularHomeomorph.apply_symm_apply p)
      rw [antipodalResolutionRegularHomeomorph_apply] at he
      change antipodalNorm (antipodalResolutionMap x.1) < 1 / 4
      rw [he]
      exact q.1.property⟩, x.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : ResolutionOffExceptional => x.1)
      (antipodalResolutionRegularHomeomorph.symm_apply_apply ⟨x.1.1, x.property⟩)
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : RegularAntipodalQuotient => x.1)
      (antipodalResolutionRegularHomeomorph.apply_symm_apply ⟨q.1.1, q.property⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hp : Continuous (fun x : resolutionBallRegular =>
        (⟨x.1.1, x.property⟩ : ResolutionOffExceptional)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact continuous_subtype_val.comp (antipodalResolutionRegularHomeomorph.continuous.comp hp)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hp : Continuous (fun q : singularModelRegular =>
        (⟨q.1.1, q.property⟩ : RegularAntipodalQuotient)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact continuous_subtype_val.comp (antipodalResolutionRegularHomeomorph.symm.continuous.comp hp)

@[simp]
theorem resolutionBallRegularHomeomorph_apply (x : resolutionBallRegular) :
    (resolutionBallRegularHomeomorph x).1 = resolutionBallMap x.1 := rfl

theorem singularChart_regular_not_singular (i : TorusFixedIndex) (x : singularModelRegular) :
    singularChart i x.1 ∉ range torusSingularPoint := by
  rintro ⟨j, hj⟩
  have h := (localTorusQuotientMap_eq_iff i j x.1.property
    antipodalVertex_mem_singularModelBall).mp
      (hj.symm.trans (localTorusQuotientMap_vertex j).symm)
  exact x.property h.2

/-- The actual punctured singular chart, with target the smooth free quotient. -/
@[expose] def singularRegularChart (i : TorusFixedIndex) :
    C(singularModelRegular, FreeTorusQuotient) where
  toFun x := freeTorusQuotientHomeomorph.symm
    ⟨singularChart i x.1, singularChart_regular_not_singular i x⟩
  continuous_toFun := by fun_prop

@[simp]
theorem freeTorusQuotientInclusion_singularRegularChart (i : TorusFixedIndex)
    (x : singularModelRegular) :
    freeTorusQuotientInclusion (singularRegularChart i x) = singularChart i x.1 :=
  congrArg Subtype.val (freeTorusQuotientHomeomorph.apply_symm_apply _)

theorem isOpenEmbedding_singularRegularChart (i : TorusFixedIndex) :
    IsOpenEmbedding (singularRegularChart i) := by
  have hcomp : IsOpenEmbedding (freeTorusQuotientInclusion ∘ singularRegularChart i) := by
    convert (isOpenEmbedding_singularChart i).comp
      singularModelRegular.isOpen.isOpenEmbedding_subtypeVal using 1
    funext x
    exact freeTorusQuotientInclusion_singularRegularChart i x
  exact (isOpenEmbedding_freeTorusQuotientInclusion.of_comp_iff _).mp hcomp

end Smoothability.Kummer
