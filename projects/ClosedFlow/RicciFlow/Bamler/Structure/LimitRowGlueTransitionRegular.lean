/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionRegularPiece

/-! # Regularity of the transitions of a local atlas over three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a), (b)), gluing of the chartwise maps; Hamilton 1995, §4.

`limitRowGlueTransitionRegular_of_children` proves `LimitRowGlueTransitionRegularStatement E`
(`LimitRowGlueTransitionMapsPiece.lean`) from the children of
`LimitRowGlueTransitionRegularPiece.lean`: the smoothness child gives the joint and slice
smoothness parts of a `C⁰` family; the slice and joint `C^∞` children turn these into the two
convergence parts. The proof is an assembly of the four parts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Regularity of transitions over the smoothness, slice and joint `C^∞` children.** -/
theorem limitRowGlueTransitionRegular_of_children
    (hsmooth : LimitRowGlueTransitionSmoothStatement.{u} E)
    (hslice : LimitRowGlueTransitionSliceCInfStatement.{u} E)
    (hjoint : LimitRowGlueTransitionJointCInfStatement.{u} E) :
    LimitRowGlueTransitionRegularStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ hτ
  obtain ⟨hjs, hss⟩ := hsmooth Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ hτ
  exact ⟨hjs, hjoint Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ hτ hjs, hss,
    hslice Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ hτ hss⟩

end RicciFlow.Bamler.Structure
