import RicciFlow.Bamler.Structure.Thm1569ScalarLimitPassageProof

/-! Axiom check for job J585: Theorem 15.69 (Sc-2) `Thm1569ScalarLimitPassageStatement`, closed
over (Sc-2a) chart Fatou, itself closed over (Sc-2a1) the pull-back comparison family; (Sc-2b)
(continuity, kernel positivity, open-positive volume) proved. The `example` checks the glue's
type against the frozen node. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hpull : Thm1569ScalarChartPullbackStatement.{u} E) :
    Thm1569ScalarLimitPassageStatement.{u} E :=
  thm1569ScalarLimitPassage_of_pullback hpull

#print axioms thm1569ChartKernel_contMDiff
#print axioms thm1569ChartKernel_pos
#print axioms thm1569ChartPotential_contMDiff
#print axioms eq_zero_of_continuous_of_lintegral_ofReal_eq_zero
#print axioms thm1569ScalarChartFatou_of_pullback
#print axioms thm1569ScalarLimitPassage_of_fatou
#print axioms thm1569ScalarLimitPassage_of_pullback
