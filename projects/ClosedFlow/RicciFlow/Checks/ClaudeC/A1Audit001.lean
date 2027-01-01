import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqConv
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqLocal
import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqSeqMin
import RicciFlow.Checks.ClaudeC.G2LocalAudit001

/-! Axiom audit (Lane C): A1 (`G2DistSqConvStatement`) over uniform normal coordinates
(`G2NormalCoordStatement`, open); the localization lemma `coordEDistLocal` (proved); M4 stated. -/

open RicciFlow.Analysis.Manifold

#print axioms g2DistSqConv_of_normal
#print axioms coordEDistLocal
#print axioms coordEDist_congr_quad
#print axioms le_length_of_exit
#print axioms exists_le_length_of_coercive

/-- G2 over the uniform normal coordinate child alone. -/
theorem g2_of_normalCoord (hN : G2NormalCoordStatement) :
    ParamCenterOfMassConvergenceStatement :=
  g2_of_distSqConv (g2DistSqConv_of_normal hN)

#print axioms g2_of_normalCoord
