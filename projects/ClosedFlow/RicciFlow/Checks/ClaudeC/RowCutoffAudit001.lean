import RicciFlow.Bamler.Structure.ConeLimitRowCutoff

/-! Axiom audit (Claude C): the row cutoff child `RowCutoffLaplacianStatement`, proved as
`rowCutoffLaplacian`, and with it the kernel concentration child. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The proof has exactly the frozen type, and closes the kernel concentration child. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} :
    RowCutoffLaplacianStatement.{u} E k ∧ RowShellKernelConcentrationStatement.{u} E k :=
  ⟨rowCutoffLaplacian, rowShellKernelConcentration_of_cutoff rowCutoffLaplacian⟩

#print RicciFlow.Bamler.Structure.RowCutoffLaplacianStatement
#print axioms RicciFlow.Bamler.Structure.rowCutoffLaplacian
#print axioms RicciFlow.Bamler.Structure.rowShellKernelConcentration_of_cutoff
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.injOn_chart
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.eventually_chart_comp_symm
#print axioms RicciFlow.Bamler.Structure.RowCutoff.laplacian_localPull_cross
#print axioms RicciFlow.Bamler.Structure.RowCutoff.laplacian_eq_lapJet
#print axioms RicciFlow.Bamler.Structure.RowCutoff.exists_eventually_abs_lapJet_le
#print axioms RicciFlow.Bamler.Structure.RowCutoff.exists_smooth_pushforward
