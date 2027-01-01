/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastSliceGramGenProof
import RicciFlow.Bamler.Structure.CentredPastLinearCoordinatesGenSplit

/-! # Axiom check J87: child A2c `centredPastSliceGramGen`

`CentredPastSliceGramGenProof.lean`: the space-time chart Gram `L²` decay in dimension `n` and
the Gram matrix at the centre of the past slice.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.eventually_spatialGram_leGen
#print axioms RicciFlow.Bamler.Structure.centredSplittingChartGramL2DecayGen
#print axioms RicciFlow.Bamler.Structure.centredPastSliceGramGen_of_gramL2
#print axioms RicciFlow.Bamler.Structure.centredPastSliceGramGen

/-- The proved child has exactly the frozen type of A2c. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : RicciFlow.Bamler.Structure.CentredPastSliceGramStatementGen.{0} E n :=
  RicciFlow.Bamler.Structure.centredPastSliceGramGen n
