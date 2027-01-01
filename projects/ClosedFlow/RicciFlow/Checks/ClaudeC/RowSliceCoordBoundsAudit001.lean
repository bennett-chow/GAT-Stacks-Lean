import RicciFlow.Bamler.Structure.ConeLimitRowSliceCoordinateBounds

/-! Axiom audit (Claude C): the row-slice coordinate estimate child
`RowSliceCoordinateBoundsStatement` of `ConeLimitRowSliceSplitting.lean`, closed over Lane A's
parabolic interior estimate core. -/

universe u uE

open RicciFlow.Bamler.Structure RicciFlow.Analysis.Heat.ParabolicInterior in
/-- The proof has exactly the frozen type, over the two core statements only. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hconj : ParabolicInteriorChartBoundConjugateStatement.{u} E) :
    RowSliceCoordinateBoundsStatement.{u} E k :=
  rowSliceCoordinateBounds_of_core hheat hconj

#print RicciFlow.Bamler.Structure.RowSliceCoordinateBoundsStatement
#print axioms RicciFlow.Bamler.Structure.rowSliceCoordinateBounds_of_core
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.injOn_chart
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.eventually_chart_comp_symm
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.chartMetric_window
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.kernel_window_floor
