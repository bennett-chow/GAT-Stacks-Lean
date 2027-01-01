import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqSeqMinFast
import RicciFlow.Checks.ClaudeC.A1Audit003

/-! Axiom audit (Lane C): M4 `G2SeqGeodesicMinimizingStatement` over the fast-subsequence
interpolation child `G2FastInterpStatement`, hence A1 and G2 over that child alone. -/

open RicciFlow.Analysis.Manifold

#print axioms IsCoordGeodesic.speed_eq_of_le
#print axioms IsCoordGeodesic.norm_sub_le_of_stay
#print axioms IsCoordGeodesic.norm_sub_le_of_small
#print axioms g2SeqGeodesicMinimizing_of_fast

/-- A1 over the fast-subsequence interpolation child. -/
theorem g2DistSqConv_of_fast (hF : G2FastInterpStatement) : G2DistSqConvStatement :=
  g2DistSqConv_of_M4 (g2SeqGeodesicMinimizing_of_fast hF)

/-- G2 over the fast-subsequence interpolation child. -/
theorem g2_of_fast (hF : G2FastInterpStatement) : ParamCenterOfMassConvergenceStatement :=
  g2_of_M4 (g2SeqGeodesicMinimizing_of_fast hF)

#print axioms g2DistSqConv_of_fast
#print axioms g2_of_fast
