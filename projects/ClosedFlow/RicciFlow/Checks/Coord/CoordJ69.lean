/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardHeatDefectGenProof
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.CentredPastSliceJetBoundsGenProof

/-! # Axiom check J69: the forward coordinates and the past flat charts import together

The subsequence lemmas `CentredChartsRegularGen.subseq` and `FlatWindowConvergesGen.subseq` now
live once, in `CentredGenSubseq.lean`, so the J46/J61 and J47 trees import together.
Part 2: child A2a `centredPastSliceJetBoundsGen` (`CentredPastSliceJetBoundsGenProof.lean`).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.CentredChartsRegularGen.subseq
#print axioms RicciFlow.Bamler.Structure.FlatWindowConvergesGen.subseq
#print axioms RicciFlow.Bamler.Structure.centredForwardCoordinatesGen
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsGen_of_children
#print axioms RicciFlow.Bamler.Structure.pastChartCoordGen_eventually_contDiffOn
#print axioms RicciFlow.Bamler.Structure.centredPastSliceJetBoundsGen
