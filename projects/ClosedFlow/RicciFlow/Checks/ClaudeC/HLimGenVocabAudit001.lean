/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenVocabulary
import RicciFlow.Bamler.Structure.HLimGenFloorPack

/-! Audit of hLim general-`n` port rows 1 and 2 (vocabulary, floor pack, bundle). -/

set_option linter.style.longLine false

open RicciFlow.Bamler.Structure

#check @CentredChartsRegularGen
#check @FlatWindowConvergesGen
#check @FlatSliceConvergesGen
#check @LinearCoordinatesConvergeGen
#check @FiberFloorPack
#check @fiberFloorGen
#check @fiberFloorFour
#check @CentredSplitRowsGen
#check @CentredSplitStaticEntropyLimitBundledGen

#print axioms centredChartsRegularGen_four
#print axioms flatWindowConvergesGen_four
#print axioms flatSliceConvergesGen_four
#print axioms linearCoordinatesConvergeGen_four
#print axioms CentredChartsRegularGen.of_euclideanChartsConverge
#print axioms linearCoordinatesConvergeGen_iff_splitCoordinatesConverge
#print axioms fiberFloorGen_iff
#print axioms fiberFloorFour_iff
#print axioms CentredSplitRowsGen.mono
#print axioms centredSplitStaticEntropyLimitBundledGen_anti
#print axioms centredSplitStaticEntropyLimitStatementGen_iff_bundled
#print axioms centredSplitStaticEntropyLimitStatementGen_of_bundled
#print axioms centredSplitRowsGen_four_of_fiber
