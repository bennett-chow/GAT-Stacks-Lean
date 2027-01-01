import RicciFlow.Analysis.Manifold.CenterOfMassParamFarEnergy
import RicciFlow.Analysis.Manifold.CenterOfMassParamArgmin
import RicciFlow.Analysis.Manifold.CenterOfMassParamConvGlue

/-! Axiom audit (Chat C): local G2 over its children; B, A2 and A3 proved, A1 open. -/

open RicciFlow.Analysis.Manifold

#print axioms eventually_dist_lt_of_mapCInf
#print axioms paramCenterOfMassConvLocal_of_children
#print axioms exists_uniform_lower_of_pos
#print axioms eventually_coercive_of_conv
#print axioms coordEDist_le_of_segment
#print axioms exists_le_coordEDist_of_coercive
#print axioms g2FarEnergy
#print axioms branchEnergyConv
#print axioms g2LocalBranch_of_children
#print axioms convArgmin

/-- Local G2 over child A1 alone. -/
theorem g2Local_of_distSqConv (h1 : G2DistSqConvStatement) :
    ParamCenterOfMassConvLocalStatement :=
  paramCenterOfMassConvLocal_of_children (g2LocalBranch_of_children h1 convArgmin) g2FarEnergy

/-- G2 over child A1 alone. -/
theorem g2_of_distSqConv (h1 : G2DistSqConvStatement) : ParamCenterOfMassConvergenceStatement :=
  paramCenterOfMassConvergence_of_local (g2Local_of_distSqConv h1)

#print axioms g2Local_of_distSqConv
#print axioms g2_of_distSqConv
