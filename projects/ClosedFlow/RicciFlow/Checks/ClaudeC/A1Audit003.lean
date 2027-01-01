import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFlowExist
import RicciFlow.Checks.ClaudeC.A1Audit001

/-! Axiom audit (Lane C): `G2NormalCoordStatement` over M1′ `G2SeqGeodFlowStatement` and M4
`G2SeqGeodesicMinimizingStatement` (glue proved, M3 `seqExpInverse` proved; M1, M2 bypassed);
M1′ proved (`g2SeqGeodFlow`), so A1 and G2 rest on M4 alone. -/

open RicciFlow.Analysis.Manifold

#print axioms field_mapCInf
#print axioms eventually_isCoordMetricOn
#print axioms isCoordGeodesic_of_integralCurve
#print axioms integralCurve_of_isCoordGeodesic
#print axioms endpoint_eq_of_isCoordGeodesic
#print axioms flowEnd_contDiffOn
#print axioms flowEnd_mapCInf
#print axioms exp_of_flow
#print axioms g2NormalCoord_symm_of_flow
#print axioms g2NormalCoord_of_flow

/-- A1 over M1′ and M4. -/
theorem g2DistSqConv_of_flow4 (h1 : G2SeqGeodFlowStatement)
    (h4 : G2SeqGeodesicMinimizingStatement) : G2DistSqConvStatement :=
  g2DistSqConv_of_normal (g2NormalCoord_of_flow h1 h4)

/-- G2 over M1′ and M4. -/
theorem g2_of_flow4 (h1 : G2SeqGeodFlowStatement) (h4 : G2SeqGeodesicMinimizingStatement) :
    ParamCenterOfMassConvergenceStatement :=
  g2_of_normalCoord (g2NormalCoord_of_flow h1 h4)

#print axioms g2DistSqConv_of_flow4
#print axioms g2_of_flow4

#print axioms g2SeqGeodFlow

/-- A1 over M4 alone. -/
theorem g2DistSqConv_of_M4 (h4 : G2SeqGeodesicMinimizingStatement) : G2DistSqConvStatement :=
  g2DistSqConv_of_flow4 g2SeqGeodFlow h4

/-- G2 over M4 alone. -/
theorem g2_of_M4 (h4 : G2SeqGeodesicMinimizingStatement) :
    ParamCenterOfMassConvergenceStatement :=
  g2_of_flow4 g2SeqGeodFlow h4

#print axioms g2DistSqConv_of_M4
#print axioms g2_of_M4
