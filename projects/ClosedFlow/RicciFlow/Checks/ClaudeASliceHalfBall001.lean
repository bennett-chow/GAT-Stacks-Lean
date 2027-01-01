/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceHalfRadiusBallChartProof

/-! Axiom audit (Claude A): child 7a-3(i-c-2) of Bamler III arXiv:2009.03243v2 (`RF-30-arxiv-2.tex`
line 7142), `SliceHalfRadiusBallChartStatement`, and its three children
(`SliceHalfRadiusBallChartProof.lean`). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.halfBallWindow_isOpen
#print axioms RicciFlow.Bamler.Structure.halfBallWindow_leftAccumulation
#print axioms RicciFlow.Bamler.Structure.isCompact_closure_slicePreimage_iff
#print axioms RicciFlow.Bamler.Structure.sliceManifold_isCompact_closure_riemannianBallOf
#print axioms RicciFlow.Bamler.Structure.sliceHalfRadiusChartSurvival
#print axioms RicciFlow.Bamler.Structure.sliceFullHeightBallCompact
#print axioms RicciFlow.Bamler.Structure.sliceFullHeightBallChart
#print axioms RicciFlow.Bamler.Structure.sliceHalfRadiusBallChart
