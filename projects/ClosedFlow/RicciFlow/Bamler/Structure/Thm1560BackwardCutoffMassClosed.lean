/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560WorldlinePStarProof
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.Thm1560RowBallChartTransferProof

/-! # The cutoff mass bound of Claim 15.65, closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65 (l.5549–5566).
`Thm1560BackwardCutoffMassStatement` (`Thm1560BackwardNonSurvivorProof.lean`, the `hmass`
binder) was reduced on 2026-11-29 along the moving-base route (`thm1560BackwardCutoffMass_of_pStar`,
`Thm1560CutoffMassMoving.lean`) to three children, each since proved without hypotheses:

* `thm1560LimitGaussianUpperPStar_closed` (`Thm1560RegularStarDischarged.lean`): the uniform
  Gaussian upper bound of the limit kernel over base points in one `P*` (`Lem_limit_HK_bound`(a));
* `thm1560WorldlinePStar` (`Thm1560WorldlinePStarProof.lean`): a compact piece of a worldline
  lies in one `P*`;
* `thm1560CutoffTransportMoving_closed` (`Thm1560CutoffTransportChildren.lean`): the
  worldline/Fubini step with the moving base point `z(𝔱(x) + τ)`.

This file only assembles them, and passes the result to the Theorem 15.60 worldline consumer
`thm1560Worldline_four_of_massStar`, which then rests on `hstar` alone.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cutoff mass bound (`Thm1560BackwardCutoffMassStatement`), without hypotheses**
(Bamler III, proof of Claim 15.65, l.5549–5566): the moving-base assembly
`thm1560BackwardCutoffMass_of_pStar` over its three proved children. -/
theorem thm1560BackwardCutoffMass_closed {n Δ : ℕ} :
    Thm1560BackwardCutoffMassStatement.{u} E n Δ :=
  thm1560BackwardCutoffMass_of_pStar thm1560LimitGaussianUpperPStar_closed thm1560WorldlinePStar
    thm1560CutoffTransportMoving_closed

/-- **Theorem 15.60's worldline statement at `Δ = 4`, over `hstar` alone**: the `hmass` binder of
`thm1560Worldline_four_of_massStar` discharged by `thm1560BackwardCutoffMass_closed`. -/
theorem thm1560Worldline_four_of_star
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1560Worldline_four_of_massStar (fun _ => thm1560BackwardCutoffMass_closed) hstar

end RicciFlow.Bamler.Structure
