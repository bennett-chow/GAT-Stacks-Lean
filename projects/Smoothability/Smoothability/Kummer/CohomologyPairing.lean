/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.CohomologySplitting
public import Smoothability.Topology.ModuleCupPairing
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! # Orthogonality of the actual rational Kummer decomposition

The original open embeddings and actual singular cup product give zero cross terms.
The diagonal blocks below retain their geometric definitions; their numerical values,
and their comparison with the oriented integral intersection form, are separate obligations.
-/

public section
noncomputable section

namespace Smoothability.Kummer

/-- Extension of a regular-part class with zero restriction on all resolution pieces. -/
@[expose] def regularCohomologyExtension :
    singularModuleCohomology ℚ 2 FreeTorusQuotient →ₗ[ℚ]
      singularModuleCohomology ℚ 2 Surface :=
  surfaceCohomologyTwoGluingEquiv.symm.toLinearMap.comp (LinearMap.inl ℚ _ _)

/-- Extension of a resolution-part class with zero restriction on the regular part. -/
@[expose] def resolutionCohomologyExtension :
    singularModuleCohomology ℚ 2 ResolutionPieces →ₗ[ℚ]
      singularModuleCohomology ℚ 2 Surface :=
  surfaceCohomologyTwoGluingEquiv.symm.toLinearMap.comp (LinearMap.inr ℚ _ _)

theorem regularCohomologyExtension_apply (a : singularModuleCohomology ℚ 2 FreeTorusQuotient) :
    regularCohomologyExtension a = surfaceCohomologyTwoGluingEquiv.symm (a, 0) := rfl

theorem resolutionCohomologyExtension_apply (b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    resolutionCohomologyExtension b = surfaceCohomologyTwoGluingEquiv.symm (0, b) := rfl

/-- Every actual class is the sum of its two naturally extended restrictions. -/
theorem surfaceCohomologyTwo_extension_sum
    (a : singularModuleCohomology ℚ 2 FreeTorusQuotient)
    (b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    regularCohomologyExtension a + resolutionCohomologyExtension b =
      surfaceCohomologyTwoGluingEquiv.symm (a, b) := by
  rw [regularCohomologyExtension_apply, resolutionCohomologyExtension_apply, ← map_add]
  congr 1
  simp

/-- The actual cup product of a regular class with a resolution class is zero. -/
theorem surface_cup_regular_resolution_eq_zero
    (a : singularModuleCohomology ℚ 2 FreeTorusQuotient)
    (b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    singularModuleCup ℚ 2 2 4 rfl
      (regularCohomologyExtension a) (resolutionCohomologyExtension b) = 0 := by
  apply singularModuleCup_eq_zero_of_embedding_cover ℚ
    (OpenGluing.left kummerGluing) (OpenGluing.isOpenEmbedding_left kummerGluing)
    (OpenGluing.right kummerGluing) (OpenGluing.isOpenEmbedding_right kummerGluing)
    (OpenGluing.range_left_union_range_right kummerGluing)
  · exact surfaceCohomologyTwoGluingEquiv_symm_right a 0
  · exact surfaceCohomologyTwoGluingEquiv_symm_left 0 b

/-- The reverse cross term is zero by the same actual cover, without a symmetry assumption. -/
theorem surface_cup_resolution_regular_eq_zero
    (a : singularModuleCohomology ℚ 2 FreeTorusQuotient)
    (b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    singularModuleCup ℚ 2 2 4 rfl
      (resolutionCohomologyExtension b) (regularCohomologyExtension a) = 0 := by
  apply singularModuleCup_eq_zero_of_embedding_cover ℚ
    (OpenGluing.right kummerGluing) (OpenGluing.isOpenEmbedding_right kummerGluing)
    (OpenGluing.left kummerGluing) (OpenGluing.isOpenEmbedding_left kummerGluing)
    (by rw [Set.union_comm]; exact OpenGluing.range_left_union_range_right kummerGluing)
  · exact surfaceCohomologyTwoGluingEquiv_symm_left 0 b
  · exact surfaceCohomologyTwoGluingEquiv_symm_right a 0

/-- The cup class itself splits into its two diagonal contributions. -/
theorem surface_cup_split
    (a c : singularModuleCohomology ℚ 2 FreeTorusQuotient)
    (b d : singularModuleCohomology ℚ 2 ResolutionPieces) :
    singularModuleCup ℚ 2 2 4 rfl
      (surfaceCohomologyTwoGluingEquiv.symm (a, b))
      (surfaceCohomologyTwoGluingEquiv.symm (c, d)) =
        singularModuleCup ℚ 2 2 4 rfl
          (regularCohomologyExtension a) (regularCohomologyExtension c) +
        singularModuleCup ℚ 2 2 4 rfl
          (resolutionCohomologyExtension b) (resolutionCohomologyExtension d) := by
  rw [← surfaceCohomologyTwo_extension_sum, ← surfaceCohomologyTwo_extension_sum]
  simp only [map_add, LinearMap.add_apply, surface_cup_regular_resolution_eq_zero,
    surface_cup_resolution_regular_eq_zero, add_zero, zero_add]

/-- The actual regular-part block, evaluated on the given global four-cycle class. -/
@[expose] def surfaceRegularPairing (u : singularModuleHomology ℚ 4 Surface) :
    LinearMap.BilinForm ℚ (singularModuleCohomology ℚ 2 FreeTorusQuotient) :=
  (singularModuleIntersection ℚ u).comp regularCohomologyExtension regularCohomologyExtension

/-- The actual resolution-part block, evaluated on the given global four-cycle class. -/
@[expose] def surfaceResolutionPairing (u : singularModuleHomology ℚ 4 Surface) :
    LinearMap.BilinForm ℚ (singularModuleCohomology ℚ 2 ResolutionPieces) :=
  (singularModuleIntersection ℚ u).comp resolutionCohomologyExtension resolutionCohomologyExtension

/-- The original restriction equivalence splits actual cup evaluation orthogonally. -/
theorem surfaceIntersection_split (u : singularModuleHomology ℚ 4 Surface)
    (a b : singularModuleCohomology ℚ 2 Surface) :
    singularModuleIntersection ℚ u a b =
      surfaceRegularPairing u (surfaceCohomologyTwoGluingEquiv a).1
        (surfaceCohomologyTwoGluingEquiv b).1 +
      surfaceResolutionPairing u (surfaceCohomologyTwoGluingEquiv a).2
        (surfaceCohomologyTwoGluingEquiv b).2 := by
  have h := surface_cup_split (surfaceCohomologyTwoGluingEquiv a).1
    (surfaceCohomologyTwoGluingEquiv b).1 (surfaceCohomologyTwoGluingEquiv a).2
    (surfaceCohomologyTwoGluingEquiv b).2
  simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply] at h
  change singularModuleEvaluation ℚ 4 (singularModuleCup ℚ 2 2 4 rfl a b) u = _
  rw [h, map_add, LinearMap.add_apply]
  rfl

/-- An actual bilinear isometry; no values are assigned to the two diagonal blocks. -/
@[expose] def surfaceIntersectionGluingIsometry (u : singularModuleHomology ℚ 4 Surface) :
    (singularModuleIntersection ℚ u).IsometryEquiv
      ((surfaceRegularPairing u).prod (surfaceResolutionPairing u)) where
  toLinearEquiv := surfaceCohomologyTwoGluingEquiv
  map_app' a b := by
    rw [LinearMap.BilinForm.prod_apply]
    exact (surfaceIntersection_split u a b).symm

end Smoothability.Kummer
