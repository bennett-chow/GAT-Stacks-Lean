/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring
import RicciFlow.Bamler.Structure.Thm1569ContinuationProof
import RicciFlow.Bamler.Structure.Thm1569EntropyConstancyProof
import RicciFlow.Bamler.Structure.Nash1545Closed
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed

/-! # Theorems 15.60 and 15.69 with Theorem 15.45 (a)' and (b)' discharged

Lane B proved 15.45 (a)' (`nashTransferEntropyConvergence'`) and 15.45 (b)' (`thm1545b'`);
Lane A proved radius selection (`thm1528RadiusSelection`). This file removes those hypotheses
from the worldline (Claim 15.65) and completeness (Theorem 15.69) compositions. -/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Claim 15.65 (`Thm1560WorldlineStatement`)** over its children, with 15.45 (a)'
discharged by `nashTransferEntropyConvergence'`. -/
theorem thm1560Worldline_of_children'' {n Δ : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hg : ∀ [NeZero (Module.finrank ℝ E)], Lem1516gStatement.{u} E)
    (hN : Thm1560NashConstancyStatement.{u} E n Δ)
    (hLoc : Thm1560LocalSurvivalStatement.{u} E n Δ)
    (hSmall : Thm1560SmallScaleNashStatement.{u} E n Δ) :
    Thm1560WorldlineStatement.{u} E n Δ :=
  thm1560Worldline_of_children' hRic hK (nashTransferEntropyConvergence' E) hg hN hLoc hSmall

/-- **Theorem 15.69, completeness (`Δ ≥ 3`)** over entropy constancy and the endpoint-limit
child, with 15.45 (b)' discharged by `thm1545b'`. -/
theorem thm1569Completeness_of_endpointLimit' {n Δ : ℕ}
    (hEnt : Thm1569EntropyConstancyStatement.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_endpointLimit hEnt hA (thm1545b' E)

/-- **Theorem 15.69, completeness (`Δ ≥ 3`)** over its remaining leaves, with 15.45 (b)'
(`thm1545b'`) and radius selection (`thm1528RadiusSelection`) discharged. -/
theorem thm1569Completeness_of_leaves' {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hback : Thm1569BackwardNonSurvivorNullStatement.{u} E n Δ)
    (hopen : Thm1569SurvivorsOpenStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_leaves hcov thm1528RadiusSelection hback hopen hT hA (thm1545b' E)

end RicciFlow.Bamler.Structure
