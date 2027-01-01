import RicciFlow.Bamler.Structure.ConeLimitRadialWindowBounds

/-! Axiom audit (Claude C): the two analytic window children of
`ConeLimitRadialWindowConvergence.lean`, closed over Lane A's parabolic interior estimate
core, and through them the time-window convergence child `RadialWindowConvergenceStatement`. -/

universe u uE

open RicciFlow.Bamler.Structure RicciFlow.Analysis.Heat.ParabolicInterior in
/-- The proofs have exactly the frozen types, and close the window convergence child over the
two core statements only. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hconj : ParabolicInteriorChartBoundConjugateStatement.{u} E) :
    RadialWindowPotentialBoundsStatement.{u} E k ∧
      RadialWindowCoordinateBoundsStatement.{u} E k ∧
      RadialWindowConvergenceStatement.{u} E k :=
  ⟨radialWindowPotentialBounds_of_core hconj, radialWindowCoordinateBounds_of_core hheat hconj,
    radialWindowConvergence_of_children (radialWindowPotentialBounds_of_core hconj)
      (radialWindowCoordinateBounds_of_core hheat hconj)⟩

#print RicciFlow.Bamler.Structure.RadialWindowPotentialBoundsStatement
#print RicciFlow.Bamler.Structure.RadialWindowCoordinateBoundsStatement
#print axioms RicciFlow.Bamler.Structure.radialWindowPotentialBounds_of_core
#print axioms RicciFlow.Bamler.Structure.radialWindowCoordinateBounds_of_core
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.chartMetric_window
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.kernel_window_floor
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.setLIntegral_sq_le
#print axioms RicciFlow.Bamler.Structure.EventuallySmoothBoundedOn.neg_log
#print axioms RicciFlow.Bamler.Structure.exists_eventually_half_le_of_slice
