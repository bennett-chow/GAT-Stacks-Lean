/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjOnChildren
import RicciFlow.Bamler.Regularity.EntropyInjectivity

/-! Audit (Claude A): the five children of `CentredPastFlatChartsInjOnStatement`, the proof of
child 1 over `CentredPastCurvatureDecayStatement`, and the assembly. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.PastSliceBallCurvatureDecayStatement
#check @RicciFlow.Bamler.Structure.PastSliceEntropyShiftStatement
#check @RicciFlow.Bamler.Structure.SliceExpInjectivityOfEntropyStatement
#check @RicciFlow.Bamler.Structure.FlatWindowSliceCoefficientsStatement
#check @RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityStatement
#check @RicciFlow.Bamler.Structure.pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay
#check @RicciFlow.Bamler.Structure.centredPastFlatChartsInjOn_of_children
#print axioms RicciFlow.Bamler.Structure.pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsInjOn_of_children
open RicciFlow.Bamler.Regularity in
#print axioms exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound
