/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleTopChartRealizationProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopSingularNullProof
import RicciFlow.Bamler.Structure.LimitChartPathNeighbourhoodProof
import RicciFlow.Bamler.Structure.CentredForwardHeatDefectGenProof
import RicciFlow.Bamler.Structure.Thm1569ScalarProof

/-! # Theorem 15.69 pole Nash convergence, assembled over CSR`(n, 3)`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_NN_pass_to_limit` (l.616–620) at
the pole, i.e. `Thm_NN_in_limit` (a) (l.5251) with `Cor_RRstar_RR` (l.5264) and the every-scale
nullity `ν_{x₀;s}(𝒮_s) = 0` (l.608, at `Δ ≥ 3` by Theorem 15.28(b), l.4996). The node is
`Thm1569PoleNashConvergenceStatement` (`Thm1569SelfsimilarConstantProof.lean`).

## Leaves of `thm1569PoleNashConvergence_of_singularNull`

* setting `thm1569PoleTopSetting` and restriction `thm1569PoleTopRestrictNash`: proved;
* chart realization `thm1569PoleTopChartRealization`: proved;
* radius transfer `Thm1569PoleTopRadiusTransferStatement`: proved here
  (`thm1569PoleTopRadiusTransfer`) from the proved primed Nash core `nashTransferCore'`
  (`LimitChartPathNeighbourhoodProof.lean`, over the J48 radius children), NOT from
  `nashTransferCore'_of_rowStarCover_sweep`;
* singular-slice nullity `Thm1569PoleTopSingularNullStatement`: open; proved over
  CSR`(n, 3)` (`thm1569PoleTopSingularNull_of_csrThree`). At `Δ = 1` the source gives the
  nullity only for almost every scale (l.5261), so CSR`(n, 3)` is the remaining binder; box
  2.18 already derives it from the spine leaves A and `hDevWA`.

## Results

* `thm1569PoleTopRadiusTransfer`, `thm1569PoleTopRegularStar`: unconditional.
* `thm1569PoleNashConvergence_of_poleSingularNull`: the node over the nullity alone.
* `thm1569PoleNashConvergence_of_csrThree`, `…_of_spineLeaves`: the node over CSR`(n, 3)`,
  respectively over spine leaves A and `hDevWA` (leaf C is the proved
  `centredForwardCoordinatesGen`).
* `thm1569Scalar_of_csrThree_rowW_limitPassage`: Theorem 15.69 `hS`
  (`Thm1569ScalarStatement`) over CSR`(n, 3)`, (Sc-1a) `Thm1569RowWEntropyOfNashStatement` and
  (Sc-2) `Thm1569ScalarLimitPassageStatement`; `thm1569Scalar_euclidean_of_spineLeaves` is the
  same in the shape of the `hS` binder of `bamStruct_thm_2_18_coneALE`.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 1 of the pole `ℛ ⊆ ℛ*(C')`, proved**: the radius transfer within the closed-top
correspondence from the proved primed Nash core `nashTransferCore'` (J48 radius children). -/
theorem thm1569PoleTopRadiusTransfer : Thm1569PoleTopRadiusTransferStatement.{u} E :=
  thm1569PoleTopRadiusTransfer_of_nashTransferCore' E nashTransferCore'

/-- **`Cor_RRstar_RR` within the closed-top correspondence `C'`, proved** (radius transfer and
chart realization both proved). -/
theorem thm1569PoleTopRegularStar : Thm1569PoleTopRegularStarStatement.{u} E :=
  thm1569PoleTopRegularStar_of_radiusTransfer E (thm1569PoleTopRadiusTransfer E)

/-- **The pole Nash convergence over the singular-slice nullity alone.** -/
theorem thm1569PoleNashConvergence_of_poleSingularNull
    (hsing : Thm1569PoleTopSingularNullStatement.{u} E) :
    Thm1569PoleNashConvergenceStatement.{u} E :=
  thm1569PoleNashConvergence_of_radiusTransfer_singularNull E (thm1569PoleTopRadiusTransfer E)
    hsing

/-- **The pole Nash convergence over CSR`(n, 3)` alone** (Assumption 15.6 at `Δ = 3` in every
dimension), the nullity by `thm1569PoleTopSingularNull_of_csrThree`. -/
theorem thm1569PoleNashConvergence_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3) :
    Thm1569PoleNashConvergenceStatement.{u} E :=
  thm1569PoleNashConvergence_of_poleSingularNull E (thm1569PoleTopSingularNull_of_csrThree hcsr)

/-- **The pole Nash convergence over the spine leaves A and `hDevWA`** (leaf C proved). -/
theorem thm1569PoleNashConvergence_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    Thm1569PoleNashConvergenceStatement.{u} E :=
  thm1569PoleNashConvergence_of_csrThree E
    (canonicalSplittingRegularityThree_of_spineLeaves hA
      (fun n _ => centredForwardCoordinatesGen n _) hDevWA)

/-- **Theorem 15.69 `hS` over CSR`(n, 3)`, (Sc-1a) and (Sc-2)**: `thm1569Scalar_of_leaves`
with the pole Nash convergence discharged by `thm1569PoleNashConvergence_of_csrThree`. -/
theorem thm1569Scalar_of_csrThree_rowW_limitPassage
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3)
    (hWent : Thm1569RowWEntropyOfNashStatement.{u} E)
    (hpass : Thm1569ScalarLimitPassageStatement.{u} E) :
    Thm1569ScalarStatement.{u} E :=
  thm1569Scalar_of_leaves (thm1569PoleNashConvergence_of_csrThree E hcsr) hWent hpass

end Generic

/-- **Theorem 15.69 `hS` in the shape of the `hS` binder of `bamStruct_thm_2_18_coneALE`**, over
the spine leaves A and `hDevWA` (the box's own binders), (Sc-1a) and (Sc-2). -/
theorem thm1569Scalar_euclidean_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hWent : ∀ (n : ℕ) [NeZero n],
      Thm1569RowWEntropyOfNashStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hpass : ∀ (n : ℕ) [NeZero n],
      Thm1569ScalarLimitPassageStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  fun n _ => thm1569Scalar_of_leaves
    (thm1569PoleNashConvergence_of_spineLeaves (EuclideanSpace ℝ (Fin n)) hA hDevWA)
    (hWent n) (hpass n)

end RicciFlow.Bamler.Structure
