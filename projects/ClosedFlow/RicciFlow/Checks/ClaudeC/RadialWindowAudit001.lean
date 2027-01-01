import RicciFlow.Bamler.Structure.ConeLimitRadialWindow

/-! Axiom audit (Claude C): `RadialHessianLimitStatement`, `RadialEnergyTestStatement`
and `RadialPairingTestStatement` closed over the two window children
`RadialWindowConvergenceStatement` and `RadialWindowTransferStatement`. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The closures have exactly the frozen target types over the two children. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hW : RadialWindowConvergenceStatement.{u} E k)
    (hT : RadialWindowTransferStatement.{u} E k) :
    RadialHessianLimitStatement.{u} E k ∧ RadialEnergyTestStatement.{u} E k ∧
      RadialPairingTestStatement.{u} E k ∧ RadialIdentitiesStatement.{u} E k :=
  ⟨radialHessianLimit_of_children hW hT, radialEnergyTest_of_children hW hT,
    radialPairingTest_of_children hW hT,
    radialIdentities_of_children (radialHessianLimit_of_children hW hT)
      (radialEnergyTest_of_children hW hT) (radialPairingTest_of_children hW hT)⟩

#print axioms RicciFlow.Bamler.Structure.radialHessianLimit_of_children
#print axioms RicciFlow.Bamler.Structure.radialEnergyTest_of_children
#print axioms RicciFlow.Bamler.Structure.radialPairingTest_of_children
#print axioms RicciFlow.Bamler.Structure.radialSliceIdentities_of_window
#print axioms RicciFlow.Bamler.Structure.RadialWindow.radialPotential_zero
#print RicciFlow.Bamler.Structure.RadialWindowConvergenceStatement
#print RicciFlow.Bamler.Structure.RadialWindowTransferStatement
