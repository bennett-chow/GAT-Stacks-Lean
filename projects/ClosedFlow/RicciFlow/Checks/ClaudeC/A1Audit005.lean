import RicciFlow.Analysis.Manifold.CenterOfMassParamDistSqFastInterp
import RicciFlow.Checks.ClaudeC.A1Audit004

/-! Axiom audit (Lane C): `G2FastInterpStatement` proved, hence M4, A1 and G2 unconditional. -/

open RicciFlow.Analysis.Manifold

#print axioms contDiff_interpSeries
#print axioms norm_interpSeries_le
#print axioms eventually_cutoff_small
#print axioms cutoff_term_props
#print axioms g2FastInterp

/-- M4, unconditional. -/
theorem g2SeqGeodesicMinimizing_proved : G2SeqGeodesicMinimizingStatement :=
  g2SeqGeodesicMinimizing_of_fast g2FastInterp

/-- A1, unconditional. -/
theorem g2DistSqConv_proved : G2DistSqConvStatement := g2DistSqConv_of_fast g2FastInterp

/-- G2, unconditional. -/
theorem g2_proved : ParamCenterOfMassConvergenceStatement := g2_of_fast g2FastInterp

#print axioms g2SeqGeodesicMinimizing_proved
#print axioms g2DistSqConv_proved
#print axioms g2_proved
