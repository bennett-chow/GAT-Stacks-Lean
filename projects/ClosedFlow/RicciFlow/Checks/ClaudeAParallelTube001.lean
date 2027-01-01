/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParallelLevelTubeFiberProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeBallProof

/-! Axiom audit (Claude A): the fiber and ball children of the parallel level tube
(Bamler III arXiv:2009.03243v2, proof of `Lem_improve_rrm_10`). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.parallelLevelTubeFiber
#print axioms RicciFlow.Bamler.Structure.parallelLevelTubeBall
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.inner_gradComb_left
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.inner_gradComb_grad
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.inner_gradComb_self
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.mfderiv_contractField
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.inner_contractField_self
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.contractField_smooth
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.contractField_one
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.ofReal_abs_sub_le_mul_pathELength'
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.normF_nonneg
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.normF_sq
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.flow_eq_self
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.flow_apply_f
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.riemannianEDistOf_le_of_speed_le_exp
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.forward_flow
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.ofReal_normF_le
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.mem_component_of_edist_lt
#print axioms RicciFlow.Bamler.Structure.ParallelLevelTube.mem_levelComponent_of_edist_lt
