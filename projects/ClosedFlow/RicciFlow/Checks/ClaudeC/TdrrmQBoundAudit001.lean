import RicciFlow.Bamler.Structure.CodimTwoTdrrmBallCompactProof

/-! Axiom audit (Chat C): the Claim `eq_tdrrm_q_bound` (`CodimTwoTdrrmQBoundStatementGen`)
closed over the curvature-bound child and the ball-compactness child, and the latter closed over
the frozen regular-scale compactness child and the new uniqueness child. -/

open RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.ofReal_sqrt_le_add_riemannianEDistOf
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrm_energy_identity
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmQBoundGen_of_children
#print axioms RicciFlow.Bamler.Structure.LimitRowPointsConvergeWithin.comp
#print axioms RicciFlow.Bamler.Structure.edist_le_riemannianEDistOf_of_gradSq_le_one
#print axioms RicciFlow.Bamler.Structure.codimTwoTdrrmBallCompact_of_children

/-- The Claim over the three remaining children (curvature bound, regular-scale compactness,
uniqueness of limits within `C`). -/
theorem tdrrmQBoundAudit_assembly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (hA : CodimTwoTdrrmRowRadiusStatementGen.{0} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{0} E n)
    (huniq : CodimTwoBadRowSliceLimitUniqueStatementGen.{0} E n) :
    CodimTwoTdrrmQBoundStatementGen.{0} E n :=
  codimTwoTdrrmQBoundGen_of_children hA (codimTwoTdrrmBallCompact_of_children hcpt huniq)

#print axioms tdrrmQBoundAudit_assembly
