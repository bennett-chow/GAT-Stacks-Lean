/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.RationalRank
public import Smoothability.Topology.ModuleCohomologyGluing

/-! # Actual rational cohomology restrictions on the constructed Kummer surface -/

public section
noncomputable section

namespace Smoothability.Kummer

/-- The actual rational Mayer--Vietoris inclusion sum is bijective. -/
theorem surfaceHomologyTwo_inclusion_bijective :
    Function.Bijective
      ((singularModuleHomologyMap ℚ 2 (OpenGluing.left kummerGluing)).coprod
        (singularModuleHomologyMap ℚ 2 (OpenGluing.right kummerGluing))) := by
  have he : surfaceHomologyTwoGluingEquiv.toLinearMap =
      (singularModuleHomologyMap ℚ 2 (OpenGluing.left kummerGluing)).coprod
        (singularModuleHomologyMap ℚ 2 (OpenGluing.right kummerGluing)) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    exact surfaceHomologyTwoGluingEquiv_apply a b
  rw [← he]
  exact surfaceHomologyTwoGluingEquiv.bijective

/-- Actual pullback along the two original piece inclusions is a rational cohomology equivalence. -/
@[expose] def surfaceCohomologyTwoGluingEquiv :
    singularModuleCohomology ℚ 2 Surface ≃ₗ[ℚ]
      (singularModuleCohomology ℚ 2 FreeTorusQuotient ×
        singularModuleCohomology ℚ 2 ResolutionPieces) :=
  singularModuleCohomologyGluingEquiv 2 ℚ (OpenGluing.left kummerGluing)
    (OpenGluing.right kummerGluing) surfaceHomologyTwo_inclusion_bijective

@[simp]
theorem surfaceCohomologyTwoGluingEquiv_apply (a : singularModuleCohomology ℚ 2 Surface) :
    surfaceCohomologyTwoGluingEquiv a =
      (singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing) a,
        singularModuleCohomologyMap ℚ 2 (OpenGluing.right kummerGluing) a) := rfl

/-- Reconstruction has exactly the prescribed restriction on the original regular piece. -/
theorem surfaceCohomologyTwoGluingEquiv_symm_left
    (a : singularModuleCohomology ℚ 2 FreeTorusQuotient)
    (b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing)
      (surfaceCohomologyTwoGluingEquiv.symm (a, b)) = a :=
  congrArg Prod.fst (surfaceCohomologyTwoGluingEquiv.apply_symm_apply (a, b))

/-- Reconstruction has exactly the prescribed restriction on the original resolution pieces. -/
theorem surfaceCohomologyTwoGluingEquiv_symm_right
    (a : singularModuleCohomology ℚ 2 FreeTorusQuotient)
    (b : singularModuleCohomology ℚ 2 ResolutionPieces) :
    singularModuleCohomologyMap ℚ 2 (OpenGluing.right kummerGluing)
      (surfaceCohomologyTwoGluingEquiv.symm (a, b)) = b :=
  congrArg Prod.snd (surfaceCohomologyTwoGluingEquiv.apply_symm_apply (a, b))

/-- The actual rational cohomology dimension of the regular quotient is six. -/
theorem freeQuotient_rationalCohomologyTwo_finrank :
    Module.finrank ℚ (singularModuleCohomology ℚ 2 FreeTorusQuotient) = 6 := by
  rw [singularModuleCohomology_finrank, freeQuotient_rationalHomologyTwo_finrank]

/-- The actual rational cohomology dimension of the surface is twenty-two. -/
theorem surface_rationalCohomologyTwo_finrank :
    Module.finrank ℚ (singularModuleCohomology ℚ 2 Surface) = 22 := by
  rw [singularModuleCohomology_finrank, surface_rationalHomologyTwo_finrank_twentyTwo]

/-- The actual resolution pieces have rational second cohomology of dimension sixteen. -/
theorem resolutionPieces_rationalCohomologyTwo_finrank :
    Module.finrank ℚ (singularModuleCohomology ℚ 2 ResolutionPieces) = 16 := by
  rw [singularModuleCohomology_finrank, resolutionPieces_homologyTwo_finrank]

end Smoothability.Kummer
