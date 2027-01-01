import RicciFlow.Bamler.Structure.WorkingAssumptionTwoProved
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoProved
import RicciFlow.Bamler.Structure.ConeLimitGenProved
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoThreaded

/-! J756 audit checks (Δ = 2 on the hDevWA side; note
the project notes).

1. The `Δ = 2` inputs are hypothesis-free theorems with standard axioms, so no consumer of hDevWA
   can be in their closure: Cor 16.2 (`workingAssumptionTwo`), `CanonicalSplittingRegularity n 2`
   (`canonicalSplittingRegularity_two_proved`) and the slice-level Theorem 15.80 at
   `(n - 2, 1, 2)` (`splitConeLimitStatementGen'_two_proved`).
2. The `Δ = 2` premise of hDevWA itself is discharged by the proved `workingAssumptionTwo`. -/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms workingAssumptionTwo
#print axioms canonicalSplittingRegularity_two_proved
#print axioms splitConeLimitStatementGen'_two_proved

/-- hDevWA's premise `WorkingAssumptionStatement E 2` is supplied by a proved theorem. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : WeakBckwdsFlatDevelopmentWAStatement.{0} E) :
    WeakBckwdsFlatDevelopmentStatement.{0} E :=
  h workingAssumptionTwo
