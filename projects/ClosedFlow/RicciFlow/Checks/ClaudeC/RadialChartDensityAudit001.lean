import RicciFlow.Bamler.Structure.ConeLimitRadialChartDensity

/-! Axiom audit (Claude C): the chart density child `RadialChartDensityStatement` of
`ConeLimitRadialChartConvergence.lean`, proved as `RadialChartDensity.radialChartDensity`,
and the generic change of variables of `ParamDensityTransfer`. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The proof has exactly the frozen type, and reduces chart convergence to the integrand
child. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} :
    RadialChartDensityStatement.{u} E k ∧
      (RadialChartIntegrandStatement.{u} E k → RadialWindowChartConvergenceStatement.{u} E k) :=
  ⟨RadialChartDensity.radialChartDensity,
    radialWindowChartConvergence_of_children RadialChartDensity.radialChartDensity⟩

#print RicciFlow.Bamler.Structure.RadialChartDensityStatement
#print axioms RicciFlow.Bamler.Structure.RadialChartDensity.radialChartDensity
#print axioms RicciFlow.Bamler.Structure.RadialChartDensity.pullbackMeasure_restrict_eq
#print axioms RicciFlow.Bamler.Structure.RadialChartDensity.chartDensity_uconv
#print axioms RicciFlow.Analysis.Manifold.ParamDensityTransfer.setLIntegral_image_eq_of_paramDensity
open RicciFlow.Analysis.Manifold.ParamDensityTransfer in
#print axioms riemannianVolumeMeasure_image_eq_setLIntegral_jacobian
#print axioms RicciFlow.Analysis.Manifold.ParamDensityTransfer.paramDensity_pos_of_injective
