import RicciFlow.Bamler.Structure.ConeLimitRadialChartIntegrand

/-! Axiom audit (Claude C): the radial integrand child `RadialChartIntegrandStatement`, proved
as `RadialChartIntegrand.radialChartIntegrand`, and with it, together with the proved density
child `RadialChartDensity.radialChartDensity`, the chart convergence
`RadialWindowChartConvergenceStatement`. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The proof has exactly the frozen type, and closes the chart convergence statement. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} :
    RadialChartIntegrandStatement.{u} E k ∧ RadialWindowChartConvergenceStatement.{u} E k :=
  ⟨RadialChartIntegrand.radialChartIntegrand,
    radialWindowChartConvergence_of_children RadialChartDensity.radialChartDensity
      RadialChartIntegrand.radialChartIntegrand⟩

#print RicciFlow.Bamler.Structure.RadialChartIntegrandStatement
#print axioms RicciFlow.Bamler.Structure.RadialChartIntegrand.radialChartIntegrand
#print axioms RicciFlow.Bamler.Structure.RadialChartIntegrand.radialChartHessianFormula
#print axioms RicciFlow.Bamler.Structure.RadialChartIntegrand.chartGradInner
#print axioms RicciFlow.Bamler.Structure.RadialChartDensity.radialChartDensity
#print axioms RicciFlow.Bamler.Structure.radialWindowChartConvergence_of_children
