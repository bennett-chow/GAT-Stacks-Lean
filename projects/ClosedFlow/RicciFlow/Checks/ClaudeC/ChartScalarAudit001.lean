import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! Axiom audit (Chat C): scalar convergence at chart images along split static rows,
and static propagation closed over it. -/

open RicciFlow.Bamler.Structure in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : RowChartScalarConvergenceRowsStatement.{0} E k :=
  rowChartScalarConvergenceRows

open RicciFlow.Bamler.Structure in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : RowStaticPropagationStatement.{0} E k :=
  rowStaticPropagation_of_scalarConvergenceRows rowChartScalarConvergenceRows

#print axioms RicciFlow.Bamler.Structure.rowChartScalarConvergenceRows
#print axioms RicciFlow.Bamler.Structure.ChartScalar.metricScalarAt_eq_scalarJet
#print axioms RicciFlow.Bamler.Structure.ChartScalar.contDiffOn_joint_pullbackMetricCoefficients
#print axioms RicciFlow.Bamler.Structure.ChartScalar.mapCPConvergenceOn_affine_slice
