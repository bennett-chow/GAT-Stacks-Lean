import RicciFlow.Bamler.Structure.ConeLimitRowSliceChartChildren

/-! Axiom audit (Claude C): the measure child `RowSliceChartMeasureStatement` and the integrand
child `RowSliceChartIntegrandStatement` of `ConeLimitRowSliceWindowIdentities.lean`, proved in
`ConeLimitRowSliceChartChildren.lean`, and the window identities they close. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The proofs have exactly the frozen types, and close the two window children. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} :
    RowSliceChartMeasureStatement.{u} E k ∧ RowSliceChartIntegrandStatement.{u} E k ∧
      RowSliceWindowHessianStatement.{u} E k ∧ RowSliceWindowGramStatement.{u} E k :=
  ⟨RowSliceChart.rowSliceChartMeasure, RowSliceChart.rowSliceChartIntegrand,
    rowSliceWindowHessian_of_chartChildren RowSliceChart.rowSliceChartMeasure
      RowSliceChart.rowSliceChartIntegrand,
    rowSliceWindowGram_of_chartChildren RowSliceChart.rowSliceChartMeasure
      RowSliceChart.rowSliceChartIntegrand⟩

#print RicciFlow.Bamler.Structure.RowSliceChartMeasureStatement
#print RicciFlow.Bamler.Structure.RowSliceChartIntegrandStatement
#print axioms RicciFlow.Bamler.Structure.RowSliceChart.rowSliceChartMeasure
#print axioms RicciFlow.Bamler.Structure.RowSliceChart.rowSliceChartIntegrand
#print axioms RicciFlow.Bamler.Structure.RowSliceChart.uconv_slice_derivs
#print axioms RicciFlow.Bamler.Structure.RowSliceChart.uconv_coeff_derivs
