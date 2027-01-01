import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqInv
import RicciFlow.Checks.ClaudeC.A1Audit001

/-! Axiom audit (Lane C): `G2NormalCoordStatement` over M1-M4 (glue proved), M3 proved;
M1 `G2SeqFamilyExpStatement`, M2 `G2SeqExpConvStatement`, M4 `G2SeqGeodesicMinimizingStatement`
open. -/

open RicciFlow.Analysis.Manifold

#print axioms g2NormalCoord_symm_of_children
#print axioms g2NormalCoord_of_children
#print axioms mapCInf_clm_comp_of_eventually
#print axioms seqExpInverse

/-- A1 over M1, M2, M4 (M3 proved). -/
theorem g2DistSqConv_of_M124 (h1 : G2SeqFamilyExpStatement) (h2 : G2SeqExpConvStatement)
    (h4 : G2SeqGeodesicMinimizingStatement) : G2DistSqConvStatement :=
  g2DistSqConv_of_normal (g2NormalCoord_of_children h1 h2 seqExpInverse h4)

/-- G2 over M1, M2, M4. -/
theorem g2_of_M124 (h1 : G2SeqFamilyExpStatement) (h2 : G2SeqExpConvStatement)
    (h4 : G2SeqGeodesicMinimizingStatement) : ParamCenterOfMassConvergenceStatement :=
  g2_of_normalCoord (g2NormalCoord_of_children h1 h2 seqExpInverse h4)

#print axioms g2DistSqConv_of_M124
#print axioms g2_of_M124
