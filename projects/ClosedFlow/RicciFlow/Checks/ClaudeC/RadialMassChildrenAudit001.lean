import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMassChildren

/-! Axiom audit (Claude C): the two local children of the row shell radial mass bound.
`RowShellParabolicRadialLowerStatement` from `RadialWindowConvergenceStatement`, and
`RowShellKernelConcentrationStatement` from `RowCutoffLaplacianStatement`; with them,
`RowShellRadialMassStatement`. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The closures have exactly the frozen target types over the two named children. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hwin : RadialWindowConvergenceStatement.{u} E k)
    (hcut : RowCutoffLaplacianStatement.{u} E k) :
    RowShellParabolicRadialLowerStatement.{u} E k ∧
      RowShellKernelConcentrationStatement.{u} E k ∧ RowShellRadialMassStatement.{u} E k :=
  ⟨rowShellParabolicRadialLower_of_radialWindow hwin, rowShellKernelConcentration_of_cutoff hcut,
    rowShellRadialMass_of_children (rowShellParabolicRadialLower_of_radialWindow hwin)
      (rowShellKernelConcentration_of_cutoff hcut)⟩

#print axioms RicciFlow.Bamler.Structure.rowShellParabolicRadialLower_of_radialWindow
#print axioms RicciFlow.Bamler.Structure.rowShellKernelConcentration_of_cutoff
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.conjugate_mass_lower_of_cutoff
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.reindex
#print axioms RicciFlow.Bamler.Structure.tendsto_comp_of_mapCInf
#print RicciFlow.Bamler.Structure.RowCutoffLaplacianStatement
