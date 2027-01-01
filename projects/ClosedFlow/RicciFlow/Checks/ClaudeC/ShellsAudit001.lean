import RicciFlow.Bamler.Structure.ConeLimitProperShells

/-! Axiom audit (Chat C): `RowProperShellsStatement` closed over five row children
(`RowStaticPropagationStatement`, `RowRadialSplittingStatement`,
`RowEntropyFloorStatement`, `RowShellCompactnessStatement` (proved),
`RowUnitLinkStatement`), and the proved re-pointing and compactness pieces. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The closure has exactly the frozen target type over the five children. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k Δ : ℕ} (h1 : RowStaticPropagationStatement.{u} E k)
    (h2 : RowRadialSplittingStatement.{u} E k) (h3 : RowEntropyFloorStatement.{u} E k)
    (h5 : RowUnitLinkStatement.{u} E k) : RowProperShellsStatement.{u} E k Δ :=
  rowProperShells_of_children h1 h2 h3 rowShellCompactness h5

#print axioms RicciFlow.Bamler.Structure.rowProperShells_of_children
#print axioms RicciFlow.Bamler.Structure.shell_isCompact_of_children
#print axioms RicciFlow.Bamler.Structure.rowShellCompactness
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.repoint
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.rowPointSource
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.eventually_window
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.tendsto_rowPotential
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.chart_injOn
#print RicciFlow.Bamler.Structure.RowProperShellsStatement
