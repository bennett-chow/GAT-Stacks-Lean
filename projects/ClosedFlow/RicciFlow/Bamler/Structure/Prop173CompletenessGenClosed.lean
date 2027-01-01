/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173CompletenessGen
import RicciFlow.Bamler.Structure.Prop173ConeAnnulusChartsGen

/-! # Completeness of the limit fibers in dimension `n`, unconditional

`nSplitConeLinkCompletenessGen_of_floorChords` with its floor-chord child discharged by
`nSplitConeFloorChordsGen`. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Completeness of the limit fibers, dimension `n`** (Bamler III, proof of
`Prop_eps_reg_codim_4_weaker`, lines 7336–7345). -/
theorem nSplitConeLinkCompletenessGen (n : ℕ) :
    NSplitConeLinkCompletenessStatementGen.{u} E n :=
  nSplitConeLinkCompletenessGen_of_floorChords n (nSplitConeFloorChordsGen n)

end RicciFlow.Bamler.Structure
