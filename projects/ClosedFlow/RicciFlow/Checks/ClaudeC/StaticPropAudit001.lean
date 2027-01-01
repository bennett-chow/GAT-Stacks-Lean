import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation

/-! Axiom audit (Claude C): `RowStaticPropagationStatement` closed over the single child
`RowChartScalarConvergenceStatement`, with the proved scale-normalized criterion. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The closure has exactly the frozen target type over the one child. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (h : RowChartScalarConvergenceStatement.{u} E k) :
    RowStaticPropagationStatement.{u} E k :=
  rowStaticPropagation_of_scalarConvergence h

#print axioms RicciFlow.Bamler.Structure.rowStaticPropagation_of_scalarConvergence
#print axioms RicciFlow.Bamler.Structure.isScaleNormalizedAlmostStatic_of_pole_scalar
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.metricScalarAt_eq_zero
#print RicciFlow.Bamler.Structure.RowStaticPropagationStatement
#print RicciFlow.Bamler.Structure.RowChartScalarConvergenceStatement
