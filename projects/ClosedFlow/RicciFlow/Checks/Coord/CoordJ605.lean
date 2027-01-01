import RicciFlow.Bamler.Structure.Thm1569RowBracketIntegrableProof

/-! Axiom check for job J605: Theorem 15.69 (Sc-2a1-ii) `Thm1569RowBracketIntegrableStatement`,
proved; (Sc-2a1) then rests on (Sc-2a1-i) alone. The `example`s check the types against the
frozen nodes. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Thm1569RowBracketIntegrableStatement.{u} E :=
  thm1569RowBracketIntegrable

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h931 : Thm1569ScalarChartThm931Statement.{u} E) :
    Thm1569ScalarChartPullbackStatement.{u} E :=
  thm1569ScalarChartPullback_of_thm931 h931

#print axioms thm1569RowBracketDefect_continuous
#print axioms thm1569RowBracketIntegrable
#print axioms thm1569ScalarChartPullback_of_thm931
