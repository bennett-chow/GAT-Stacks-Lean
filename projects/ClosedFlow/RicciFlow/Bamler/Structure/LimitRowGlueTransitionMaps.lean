/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionMapsPiece

/-! # Transition maps of a local atlas over the `C⁰` and regularity children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21 and Claim 9.21.1), gluing of the chartwise maps.

`limitRowGlueTransitionMaps_of_children` proves `LimitRowGlueTransitionMapsStatement E` from
two children (`LimitRowGlueTransitionMapsPiece.lean`): a `C⁰` family of transition maps exists
(`LimitRowGlueTransitionC0Statement`), and every `C⁰` family is regular
(`LimitRowGlueTransitionRegularStatement`). The transition maps are the `C⁰` family; the
regularity child supplies the smooth fields of the same family.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Transition maps over the `C⁰` and regularity children.** -/
theorem limitRowGlueTransitionMaps_of_children
    (hC0 : LimitRowGlueTransitionC0Statement.{u} E)
    (hreg : LimitRowGlueTransitionRegularStatement.{u} E) :
    LimitRowGlueTransitionMapsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β
  obtain ⟨τ, hτ⟩ := hC0 Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β
  obtain ⟨hjs, hj, hss, hs⟩ :=
    hreg Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ hτ
  exact ⟨{ map := τ
           map_time := hτ.1
           map_eq := hτ.2.1
           tendsto := hτ.2.2
           joint_smooth := hjs
           joint := hj
           slice_smooth := hss
           slice := hs }⟩

end RicciFlow.Bamler.Structure
