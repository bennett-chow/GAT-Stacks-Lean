import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation

/-! Axiom audit (Chat C): static propagation over the row-side scalar child. -/

open RicciFlow.Bamler.Structure in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (h : RowChartScalarConvergenceRowsStatement.{0} E k) :
    RowStaticPropagationStatement.{0} E k :=
  rowStaticPropagation_of_scalarConvergenceRows h

#print axioms RicciFlow.Bamler.Structure.rowStaticPropagation_of_scalarConvergenceRows
