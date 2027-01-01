/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenScaling
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenFloor

/-! # The slicing and factor-ten layer of Proposition 17.3 in dimension `n`, over selection

Bamler III, arXiv:2009.03243v2, `Lem_curv_bound_slice` (line 6981) and `Lem_improve_rrm_10`
(lines 7078–7150). With the rescaling child (`factorTenEntropyScaleScalingGen`) and the floor
child (`splitFiberFloorOfImprovementGen`) proved, the frozen
`SelectedFiberFloorReductionStatementGen E n` rests only on the selection of good fibers,
`SplitFiberGoodSelectionStatementGen E n`.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **The slicing and factor-ten layer in dimension `n`** from the selection of good fibers. -/
theorem selectedFiberFloorReductionGen_of_selection {n : ℕ}
    (hSel : SplitFiberGoodSelectionStatementGen.{u} E n) :
    SelectedFiberFloorReductionStatementGen.{u} E n :=
  selectedFiberFloorReductionGen_of_selection_of_floor hSel (splitFiberFloorOfImprovementGen n)

end RicciFlow.Bamler.Structure
