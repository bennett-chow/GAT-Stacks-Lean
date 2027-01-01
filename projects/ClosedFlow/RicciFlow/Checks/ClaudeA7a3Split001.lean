/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceHalfRadiusBallChartChildren
import RicciFlow.Bamler.Structure.ParallelLevelTubeChildren

/-! Axiom audit (Claude A): the 7a-3 leaves `SliceHalfRadiusBallChartStatement` and
`ParallelLevelTubeStatement` closed over named children (Bamler III arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.sliceHalfRadiusBallChart_of_children
#print axioms RicciFlow.Bamler.Structure.parallelLevelTube_of_children
