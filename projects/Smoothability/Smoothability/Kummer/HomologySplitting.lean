/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.OverlapHomology
public import Smoothability.Kummer.FreeTorusHomology
public import Smoothability.Topology.ModuleHomologySigma
public import Smoothability.Topology.OpenGluingHomology

/-! # The actual rational second homology splitting of the resolved Kummer surface -/

public section
noncomputable section

namespace Smoothability.Kummer

/-- The sixteen actual bounded resolutions contribute sixteen copies of the coefficient ring. -/
@[expose] def resolutionPiecesHomologyTwoEquiv (k : Type) [CommRing k] :
    singularModuleHomology k 2 ResolutionPieces ≃ₗ[k] (TorusFixedIndex → k) :=
  (singularModuleHomologySigmaEquiv k 2 (fun _ : TorusFixedIndex => resolutionBall)).trans
    (LinearEquiv.piCongrRight fun _ => resolutionBallHomologyTwoEquiv k)

instance resolutionPieces_homologyTwo_finite (k : Type) [CommRing k] :
    Module.Finite k (singularModuleHomology k 2 ResolutionPieces) :=
  Module.Finite.equiv (resolutionPiecesHomologyTwoEquiv k).symm

/-- This computes the homology of the pieces actually used by the gluing. -/
theorem resolutionPieces_homologyTwo_finrank (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (singularModuleHomology k 2 ResolutionPieces) = 16 := by
  rw [(resolutionPiecesHomologyTwoEquiv k).finrank_eq]
  simp [TorusFixedIndex]

/-- Both adjacent homology groups of the entire actual overlap vanish rationally. -/
theorem freeAttachmentOpen_rationalHomology_subsingleton {n : ℕ} (hn : n ≠ 0) (hn' : n ≠ 3) :
    Subsingleton (singularModuleHomology ℚ n freeAttachmentOpen) := by
  let : Subsingleton (singularModuleHomology ℚ n resolutionBallRegular) :=
    resolutionBallRegular_homology_subsingleton ℚ (by norm_num) hn hn'
  let := singularModuleHomologySigma_subsingleton ℚ n
    (fun _ : TorusFixedIndex => resolutionBallRegular)
  exact (singularModuleHomologyHomeomorph ℚ n attachmentHomeomorph.symm).injective.subsingleton

instance freeAttachmentOpen_rationalHomologyOne_subsingleton :
    Subsingleton (singularModuleHomology ℚ 1 freeAttachmentOpen) :=
  freeAttachmentOpen_rationalHomology_subsingleton (by omega) (by omega)

instance freeAttachmentOpen_rationalHomologyTwo_subsingleton :
    Subsingleton (singularModuleHomology ℚ 2 freeAttachmentOpen) :=
  freeAttachmentOpen_rationalHomology_subsingleton (by omega) (by omega)

/-- The original regular-quotient and resolution-piece inclusions give the actual decomposition. -/
@[expose] def surfaceHomologyTwoGluingEquiv :
    (singularModuleHomology ℚ 2 FreeTorusQuotient ×
      singularModuleHomology ℚ 2 ResolutionPieces) ≃ₗ[ℚ] singularModuleHomology ℚ 2 Surface := by
  let : Subsingleton (singularModuleHomology ℚ (1 + 1) freeAttachmentOpen) :=
    freeAttachmentOpen_rationalHomologyTwo_subsingleton
  exact OpenGluing.moduleHomologyEquiv ℚ kummerGluing 1

/-- The decomposition uses the original inclusion maps, not abstract vector-space dimensions. -/
theorem surfaceHomologyTwoGluingEquiv_apply
    (a : singularModuleHomology ℚ 2 FreeTorusQuotient)
    (b : singularModuleHomology ℚ 2 ResolutionPieces) :
    surfaceHomologyTwoGluingEquiv (a, b) =
      singularModuleHomologyMap ℚ 2 (OpenGluing.left kummerGluing) a +
        singularModuleHomologyMap ℚ 2 (OpenGluing.right kummerGluing) b := by
  let : Subsingleton (singularModuleHomology ℚ (1 + 1) freeAttachmentOpen) :=
    freeAttachmentOpen_rationalHomologyTwo_subsingleton
  exact OpenGluing.moduleHomologyEquiv_apply ℚ kummerGluing 1 a b

/-- Actual rational second homology splits into the regular quotient and sixteen exceptional terms.
This does not assert that an integral finite-index Kummer sublattice is an integral basis. -/
@[expose] def surfaceRationalHomologyTwoEquiv :
    singularModuleHomology ℚ 2 Surface ≃ₗ[ℚ]
      (singularModuleHomology ℚ 2 FreeTorusQuotient × (TorusFixedIndex → ℚ)) :=
  surfaceHomologyTwoGluingEquiv.symm.trans
    ((LinearEquiv.refl ℚ _).prodCongr (resolutionPiecesHomologyTwoEquiv ℚ))

instance surface_rationalHomologyTwo_finite :
    Module.Finite ℚ (singularModuleHomology ℚ 2 Surface) :=
  Module.Finite.equiv surfaceRationalHomologyTwoEquiv.symm

/-- The rank calculation is reduced to the action on the regular quotient. -/
theorem surface_rationalHomologyTwo_finrank :
    Module.finrank ℚ (singularModuleHomology ℚ 2 Surface) =
      Module.finrank ℚ (singularModuleHomology ℚ 2 FreeTorusQuotient) + 16 := by
  rw [surfaceRationalHomologyTwoEquiv.finrank_eq, Module.finrank_prod]
  simp [TorusFixedIndex]

/-- The actual exceptional contribution and transfer bound the rational second Betti number. -/
theorem surface_rationalHomologyTwo_finrank_bounds :
    16 ≤ Module.finrank ℚ (singularModuleHomology ℚ 2 Surface) ∧
      Module.finrank ℚ (singularModuleHomology ℚ 2 Surface) ≤ 22 := by
  rw [surface_rationalHomologyTwo_finrank]
  have h := freeQuotient_rationalHomologyTwo_finrank_le
  omega

end Smoothability.Kummer
