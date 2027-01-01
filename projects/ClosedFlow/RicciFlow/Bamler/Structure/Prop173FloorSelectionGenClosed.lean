/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJointClosed
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusDomination

/-! # The slicing and factor-ten reduction of Proposition 17.3 in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `Prop_Slicing_c`, `Lem_curv_bound_slice` (line 6981) and
`Lem_improve_rrm_10` (lines 7078–7150), general `n`. The joint route
(`Prop173FloorSelectionGenJointClosed`) rests only on the charge-domination leaf, which is
proved (`splitChargedRadiusDominationStatementGen_holds`).

* `splitFiberGoodSelectionGen`: `SplitFiberGoodSelectionStatementGen E n`.
* `selectedFiberFloorReductionGen`: `SelectedFiberFloorReductionStatementGen E n`.

*Scope.* The good-fiber selection is unconditional. `SelectedFiberFloorReductionStatementGen`
(`Prop173FrontierGen.lean`) is itself an implication whose premises include
`EpsRegCodimTwoDomainStatement` and `CentredSplitStaticEntropyLimitStatementGen` (`hLim`, which
carries the working assumption). So the *reduction* is proved here; the floor itself still rests
on those premises.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **The good-fiber selection in dimension `n`**, unconditionally. -/
theorem splitFiberGoodSelectionGen (n : ℕ) : SplitFiberGoodSelectionStatementGen.{u} E n :=
  splitFiberGoodSelectionGen_of_domination splitChargedRadiusDominationStatementGen_holds

/-- **The slicing and factor-ten reduction of Proposition 17.3 in dimension `n`**, proved (an
implication: the floor rests on its premises `EpsRegCodimTwoDomain` and `hLim`). -/
theorem selectedFiberFloorReductionGen (n : ℕ) :
    SelectedFiberFloorReductionStatementGen.{u} E n :=
  selectedFiberFloorReductionGen_of_domination splitChargedRadiusDominationStatementGen_holds

end RicciFlow.Bamler.Structure
