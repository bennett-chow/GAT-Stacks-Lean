/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParallelLevelTubeRetractionProof

/-! Axiom audit (Claude A): the retraction of the parallel level tube, child 7a-3(ii-a-2)
`ParallelLevelTubeRetractionStatement` (Bamler III arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof
of `Lem_improve_rrm_10`, line 7142), with its flow-box child and helper lemmas. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.levelVec_apply
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.contMDiff_levelVec
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.inner_grad_comb
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.inner_comb_right
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.inner_comb_comb
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.norm_sq_eq_sum
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTubeRetraction.ofReal_norm_levelVec_sub_le
#print axioms RicciFlow.Bamler.Structure.parallelLevelTubeRetraction_of_flowBox
#print axioms RicciFlow.Bamler.Structure.parallelLevelTubeFlowBox
#print axioms RicciFlow.Bamler.Structure.parallelLevelTubeRetraction
