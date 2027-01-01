import RicciFlow.Bamler.Structure.Thm1569ChartSliceDensityJacobianProof

/-! Axiom check for job J637: Theorem 15.69 (Sc-i-w) children (w1)
`Thm1569ChartSliceDensityLimitStatement` and (w2) `Thm1569ChartSliceJacobianTendstoStatement`,
both proved; (Sc-i-w) `Thm1569ChartSliceWeightsStatement` over (w3) alone. The `example`s check
the theorems' types against the frozen nodes. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Thm1569ChartSliceDensityLimitStatement.{u} E :=
  thm1569ChartSliceDensityLimit E

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Thm1569ChartSliceJacobianTendstoStatement.{u} E :=
  thm1569ChartSliceJacobianTendsto E

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h3 : Thm1569ChartSliceJacobianMapStatement.{u} E) :
    Thm1569ChartSliceWeightsStatement.{u} E :=
  thm1569ChartSliceWeights_of_jacobianMap h3

#print axioms thm1569ChartSliceDensityLimit
#print axioms thm1569ChartSliceJacobianTendsto
#print axioms thm1569ChartSliceWeights_of_jacobianMap
