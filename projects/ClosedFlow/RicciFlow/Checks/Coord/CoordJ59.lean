/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardJointJetBoundsGenProof

/-! # Axiom check J59: joint jet bounds of the centred coordinates, dimension `n` (C1a)

`centredForwardJointJetBoundsGen_of_window` proves `CentredForwardJointJetBoundsStatementGen E n Φ`
over W; `centredForwardJointJetBoundsGen` proves it outright with W from J55.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredCoordsGen_smooth_heat
#print axioms RicciFlow.Bamler.Structure.forwardChartCoordGen_eventually_contDiffOn
#print axioms RicciFlow.Bamler.Structure.centredWindowCoordGen_uniformlySmooth
#print axioms RicciFlow.Bamler.Structure.centredForwardJointJetBoundsGen_of_window
#print axioms RicciFlow.Bamler.Structure.centredForwardJointJetBoundsGen
