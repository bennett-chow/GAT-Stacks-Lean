import RicciFlow.Bamler.Structure.ConeLimitRowSliceDiagonalCharts

/-! Axiom audit (Chat C): `RowSliceDiagonalChartsStatement` over its two named children
`RowSliceChartCoreStatement` and `RowSliceChartCoversStatement`, and the proved helpers. -/

universe u uE

open RicciFlow.Bamler.Structure in
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k Δ : ℕ) (hcore : RowSliceChartCoreStatement.{u} E k Δ)
    (hcov : RowSliceChartCoversStatement.{u} E k Δ) :
    RowSliceDiagonalChartsStatement.{u} E k Δ :=
  rowSliceDiagonalCharts_of_children hcore hcov

#print axioms RicciFlow.Bamler.Structure.rowSliceDiagonalCharts_of_children
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.comp
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.ofComp
#print axioms RicciFlow.Bamler.Structure.RowSliceCore.toPresentation
