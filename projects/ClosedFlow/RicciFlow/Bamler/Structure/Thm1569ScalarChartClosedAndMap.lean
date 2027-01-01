/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PerelmanLaplacianLocalPullProof
import RicciFlow.Bamler.Structure.Thm1569ChartSlicePotentialC2Proof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceDensityJacobianProof
import RicciFlow.Bamler.Structure.RiemannianChartJacobianContinuous
import RicciFlow.Bamler.Structure.Thm1569ScalarChartThm931Proof
import RicciFlow.Bamler.Structure.Thm1569RowBracketIntegrableProof
import RicciFlow.Bamler.Structure.Thm1569ScalarLimitPassageProof
import RicciFlow.Bamler.Structure.Thm1569RowWEntropyProof
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceAssembled
import RicciFlow.Bamler.Structure.WindowChartOrbitLocalProof

/-! # Theorem 15.69: (Sc-i-c) closed, `hS` over CSR`(n, 3)` and (w3b-loc), binder map (J678)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5609–5613).

## Results (composition only)

* `thm1569ChartSliceBracket : Thm1569ChartSliceBracketStatement E` — (Sc-i-c) CLOSED:
  J670's `thm1569ChartSliceBracket_of_c3` over (c3)
  `thm1569ChartSlicePotentialC2_of_densityLimit E (thm1569ChartSliceDensityLimit E)` (J644 over
  J637's proved (w1)).
* `thm1569ChartSliceWeights_of_imageLocal`: (Sc-i-w) over (w3b-loc)
  `RiemannianChartJacobianImageLocalStatement` alone ((w1), (w2) J637, (w3a) J669 proved).
* `thm1569ScalarLimitPassage_of_imageLocal`: (Sc-2) `Thm1569ScalarLimitPassageStatement` over
  (w3b-loc) alone.
* `thm1569Scalar_of_csrThree_imageLocal`: `hS` `Thm1569ScalarStatement` over CSR`(n, 3)` and
  (w3b-loc) ((Sc-1a) `thm1569RowWEntropyOfNash`, J584, proved);
  `thm1569Scalar_euclidean_of_devWA_imageLocal`: the same in the `hS` binder shape of the box
  2.18 closers, over `hDevWA` and (w3b-loc) (spine leaves A, C proved).

## Theorem 15.69 at `Δ = 4` (box 2.18): binder status map, HEAD 54eee28fc5 + this file

Read from the code, not kernel-checked beyond the `#print axioms` of `CoordJ678`. Paths are
under `lean/RicciFlow/Bamler/Structure/`. Top closer: `thm1569_four_coneALE`
(`ConeALEBoxesSweep.lean:174`) = `thm1569'_of_leaves` (`Thm1569PrimeNoAntecedents.lean:707`),
used by `bamStruct_thm_2_18_coneALE''` (`Box218ConeALEAssembledV2.lean:57`). Proof binders:

* `hA` selfsimilar constant (`Thm1569SelfSimilar.lean:292`): ⇐ CSR`(n, 3)` only
  (`thm1569SelfsimilarConstant_coneALE`, `ConeALEBoxesSweep.lean:106`; anchor, chart
  realization and `nashTransferCore'` proved). CSR`(n, 3)` ⇐ spine (A ✓, C ✓, `hDevWA`).
* `hS` scalar (`:324`): ⇐ CSR`(n, 3)` + (w3b-loc) (`thm1569Scalar_of_csrThree_imageLocal`,
  here). (Sc-i-c) CLOSED here; (Sc-1a), (w1), (w2), (w3a) proved; (L2) proved. OPEN: (L1)
  `RiemannianChartLIntegralStatement` (`RiemannianChartJacobianImageLocal.lean:89`) and (L3)
  `RiemannianChartJacobianPointwiseStatement` (`:198`), both J676.
* `hcut` (`Thm1569LimitCutoffStatement'`): CLOSED by J673 (534e5b7d09)
  `thm1569LimitCutoff'_euclidean` (`Thm1569HcutClosedAndNashFloor.lean:95`).
* `hEnd` (`Thm1569EndpointLimitStatement'`): ⇐ (ER-fwd) alone
  (`thm1569EndpointLimit'_of_forwardExistence`, `Thm1569HcutClosedAndNashFloor.lean:177`;
  (EL-rad), (FL-ab) proved). OPEN: (ER-fwd) `Thm1569SlabRadiusForwardExistenceStatement'`
  (`Thm1569EndpointLimitChildrenProof.lean:99`), J671.
* `hmass`, `hTr` (`hMetricLe`, `hE2`, `hMap`, `hPot`, `hMeas`, `hKer`, `hVol`), `hcov`, `hN'`:
  PROVED (`Box218ConeALEAssembled.lean`, `Box218ConeALEAssembledV2.lean`, `thm1528Cover_four`,
  `nashTransferCore'`).
* `hT` `Thm1569TensorStatement` (`Thm1569SelfSimilar.lean:309`): UNASSIGNED, no closer, no
  children. True as stated: (15.70) line 1 (l.5585), `Ric + ∇²f - g/2τ = 0` on regular charts in
  case (b); `hessTensorAt` there is the `hessFun` Hessian of the smooth chart potential. Its
  statement contains `hessTensorAt` (frozen; the guard bars it only in NEW statements), so the
  children must be restated without it: (T-1) row tensor defect `→ 0` in `L²` stated with the
  frame-sup `frameSolitonDefect` (`Box218RowPerelmanWDerivSplit.lean:70`), from Perelman's
  `W`-derivative and (Sc-1a) (not via `pointedNashBasicProperties_on_interval`); (T-2) limit
  passage as for (Sc-2) (Fatou + chart `C²` convergence: J670's (c12) jets and the closed
  (Sc-i-w) are reusable); (T-3) a generic bridge: frame defect `0` ⇒ `Thm1569SolitonEq`
  (`hessTensorAt` only inside the proof).
* `hK` `Thm1569KernelStatement` (`:343`): UNASSIGNED, no closer, no children. True as stated:
  (15.71) (l.5589), with `τ = 𝔱(x₀) - s` at each point. Check on the Gaussian: with
  `V = τ∂_t - y/2`, the parabolic dilation gives `V_{x₁}K + V_{x₀'}K = (n/2)K`, which is the
  Lean formula. It is the largest node (proof l.5615–5680 with the Claim l.5655: heat flows
  `u''`, the `L²` bound, and the kernel tie `Kⁱ ∘ ψ → K`). Split first.
* `hP` `Thm1569StructureStatement n 4` (`:386`): UNASSIGNED, no closer, no children. Read against
  l.5593–5598: `g_t = |t| g∞` (Lean `-t`, `t < 0`), `d_t = |t|^{1/2} d∞`, `X` = completion of
  `(M∞, d_{g∞})`. No defect found in this reading; it was not kernel-tested. Needs Theorem
  15.28(c),(d) at `Δ ≥ 4` (antecedent CSR`(n, Δ)`), the completeness and the dilation flow
  (`hMap`, `hPot`, `hKer`, `hVol` are its proved ingredients). Split first.

### `hDevWA`

Inside Theorem 15.69, `hDevWA` enters only through CSR`(n, 3)` for `hA` and `hS`, and only
through the pole singular-slice nullity, at `n = dim E` (`hcsr (Module.finrank ℝ E)`,
`Thm1569PoleTopSingularNullProof.lean:106`). `Thm1569Statement n Δ` already assumes
CSR`(n, Δ)`, and `CanonicalSplittingRegularity.mono_delta`
(`NoncollapsedRFLimitSubseqStarCoverUnif.lean:53`) lowers it to `Δ = 3`. A primed sibling of
`thm1569'_of_children` could pass that antecedent to `hA` and `hS` (both restated over CSR at
`dim E`). That would make Theorem 15.69 at `Δ = 4` independent of `hDevWA`. NOT DONE HERE.
Box 2.18 itself still needs `hDevWA` to supply CSR`(n, 4)` (spine) to `h1569` and to 2.4(b).
The closers of `hcut` and `hEnd` take no `hDevWA` (they use the antecedent CSR`(n, Δ)`);
`hT`, `hK` and `hP` have no closer yet. Circularity risk: hDevWA's (Gb-1)
cites `Thm1569PoleNashConvergenceStatement` (J660; J674 audit pending).

### Shortest path to a closed Theorem 15.69 at `Δ = 4`, modulo `hDevWA`

(L1) + (L3) [J676] ⇒ `hS`; (ER-fwd) [J671] ⇒ `hEnd`; then the unassigned `hT` (restated
children T-1..T-3), `hK` (split) and `hP` (split). Everything else is proved.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(Sc-i-c) CLOSED.** `Thm1569ChartSliceBracketStatement`: (c12) proved (J670) and (c3) over
the proved (w1) (J644, J637). -/
theorem thm1569ChartSliceBracket : Thm1569ChartSliceBracketStatement.{u} E :=
  thm1569ChartSliceBracket_of_c3
    (thm1569ChartSlicePotentialC2_of_densityLimit E (thm1569ChartSliceDensityLimit E))

variable (E) in
/-- **(Sc-i-w) over (w3b-loc) alone**: (w3) from the proved (w3a)
`riemannianChartJacobianContinuousOn` (J669) and the local area formula. -/
theorem thm1569ChartSliceWeights_of_imageLocal
    (hL : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E) :
    Thm1569ChartSliceWeightsStatement.{u} E :=
  thm1569ChartSliceWeights_of_jacobianMap
    (thm1569ChartSliceJacobianMap_of_local E (riemannianChartJacobianContinuousOn E) hL)

variable (E) in
/-- **(Sc-2) over (w3b-loc) alone**: (Sc-2a1-i) from (Sc-i-w) and the closed (Sc-i-c), then
(Sc-2a1) and the Fatou passage. -/
theorem thm1569ScalarLimitPassage_of_imageLocal
    (hL : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E) :
    Thm1569ScalarLimitPassageStatement.{u} E :=
  thm1569ScalarLimitPassage_of_pullback
    (thm1569ScalarChartPullback_of_thm931
      (thm1569ScalarChartThm931_of_children (thm1569ChartSliceWeights_of_imageLocal E hL)
        (thm1569ChartSliceBracket E)))

variable (E) in
/-- **Theorem 15.69 `hS` over CSR`(n, 3)` and (w3b-loc)**: (Sc-1a) `thm1569RowWEntropyOfNash`
is proved, the pole Nash convergence is over CSR`(n, 3)`. -/
theorem thm1569Scalar_of_csrThree_imageLocal
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3)
    (hL : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E) :
    Thm1569ScalarStatement.{u} E :=
  thm1569Scalar_of_csrThree_rowW_limitPassage E hcsr thm1569RowWEntropyOfNash
    (thm1569ScalarLimitPassage_of_imageLocal E hL)

end Generic

/-- **Theorem 15.69 `hS` in the binder shape of the box 2.18 closers**, over `hDevWA` and
(w3b-loc): CSR`(n, 3)` from the spine with leaves A (`centredPastFlatChartsGen`) and C
(`centredForwardCoordinatesGen`) proved. -/
theorem thm1569Scalar_euclidean_of_devWA_imageLocal
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hL : ∀ (n : ℕ) [NeZero n],
      RiemannianChartJacobianImageLocalStatement.{0, 0, 0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
  fun n _ => thm1569Scalar_of_csrThree_imageLocal (EuclideanSpace ℝ (Fin n))
    (canonicalSplittingRegularityThree_of_spineLeaves (fun _ _ => centredPastFlatChartsGen)
      (fun m _ => centredForwardCoordinatesGen m _) hDevWA) (hL n)

end RicciFlow.Bamler.Structure
