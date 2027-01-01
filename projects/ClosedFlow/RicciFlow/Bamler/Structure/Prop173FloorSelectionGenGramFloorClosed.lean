/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramFloor
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramOsc
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenKernelMass

/-! # The split-fiber Gram point and Gram floor for `k = n - 2` coordinates, closed

Bamler III, arXiv:2009.03243v2, `Lem_almost_eucl_slice_loc` (b). Both children of
`splitFiberGramPointGen_of_children` are proved (`splitFiberGramPointOscillationGen_holds`,
`splitFiberGramPointKernelMassGen_holds`), hence the Gram point and, through
`splitFiberGramFloorGen_of_gramPoint`, the Gram floor of the weighted oscillation child.
-/

namespace RicciFlow.Bamler.Structure

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The pointwise slice Gram estimate, unconditional.** -/
theorem splitFiberGramPointGen (n : ℕ) : SplitFiberGramPointStatementGen.{u} E n :=
  splitFiberGramPointGen_of_children (splitFiberGramPointOscillationGen_holds n)
    (splitFiberGramPointKernelMassGen_holds n)

/-- **The split-fiber Gram floor, unconditional.** -/
theorem splitFiberGramFloorGen (n : ℕ) : SplitFiberGramFloorStatementGen.{u} E n :=
  splitFiberGramFloorGen_of_gramPoint (splitFiberGramPointGen n)

end RicciFlow.Bamler.Structure
