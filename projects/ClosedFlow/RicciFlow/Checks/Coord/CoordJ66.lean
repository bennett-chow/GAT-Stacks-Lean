/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjectiveGenProof

/-! # Axiom check J66: child 4 of the past flat charts in dimension `n`, split

`centredPastFlatChartsInjectiveGen_of_children` closes
`CentredPastFlatChartsInjectiveStatementGen E n` over the decay binder
`CentredPastCurvatureDecayStatementGen` and one open child `PastSliceEntropyShiftStatementGen`
(`CentredPastFlatChartsInjectiveGenProof.lean`); the open image, the slice coefficients and the
coincidence rigidity are proved for every `n`.
-/

open RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.isOpen_image_of_mfderiv_injectiveGen
#print axioms RicciFlow.Bamler.Structure.FlatWindowConvergesGen.eventually_mfderiv_injective
#print axioms RicciFlow.Bamler.Structure.CentredDevelopingChartsGen.eventually_isOpen_image_ball
#print axioms RicciFlow.Bamler.Structure.rowFlatDefect_contDiffOn_closedWindowGen
#print axioms RicciFlow.Bamler.Structure.pullbackCoefficients_C2_of_windowGen
#print axioms RicciFlow.Bamler.Structure.flatWindowSliceCoefficientsGen
#print axioms RicciFlow.Bamler.Structure.pullbackCoincidenceRigidityGen
#print axioms RicciFlow.Bamler.Structure.pastSliceBallCurvatureDecayGen
#print axioms RicciFlow.Bamler.Structure.pastSliceEntropyShiftGen_four
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsInjOnGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsInjectiveGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsInjectiveGen_four_of_decay
