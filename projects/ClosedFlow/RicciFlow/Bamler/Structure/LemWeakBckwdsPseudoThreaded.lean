/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatConeHolonomy
import RicciFlow.Analysis.Manifold.ArcLengthCircleProof
import RicciFlow.Bamler.Structure.CentredFlatCoreClosedV2

/-! # `Lem_weak_bckwds_pseudo` with the working assumption threaded from its consumer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_weak_bckwds_pseudo` (lines
7165–7181, proof 7183–7300), used at line 7160 in the proof of `Lem_improve_rrm_10`.

The route `lemWeakBckwdsPseudo_of_flatDevelopment` (`FlatConeHolonomy.lean`) takes
`WorkingAssumptionStatement E 2` as a *global* binder, because the frozen
`LemWeakBckwdsPseudoStatement` has no working-assumption premise, while the cone engine
`Thm_limit_from_almost_cone` (line 7194) needs it at `Δ = 2`. A global binder cannot be
discharged inside `hLim`. In the source the lemma is applied inside Section 17, where the
working assumption is available for `Δ = 1, 2` (line 7152); in Lean the frozen `hLim`
(`CentredSplitStaticEntropyLimitStatement`) and the blow-down statements carry
`WorkingAssumptionStatement E 2` as a premise, and the caller (`prop173_frontier_*`, the
`Δ = 3` stage) supplies it from `EpsRegCodimTwoDomain` (Cor 16.2). This file threads that
premise instead of positing it.

* `LemWeakBckwdsPseudoWAStatement`: `WorkingAssumptionStatement E 2 →` the frozen lemma.
  It is weaker than the frozen statement (`lemWeakBckwdsPseudoWA_of_frozen`).
* `WeakBckwdsFlatDevelopmentWAStatement` (child, Lane C): the same premise on the analytic
  child `WeakBckwdsFlatDevelopmentStatement` (lines 7206–7298).
* `lemWeakBckwdsPseudoWA_of_flatDevelopment`: the threaded lemma over that child and the
  cone engine `hCone`, with the arc-length circle (`arcLengthCircleStatement`) discharged.

**Import conflict (why `hCone` is still a binder).** `hCone` is proved
(`splitConeLimitStatementGen'_two_proved`, `ConeLimitGenProved.lean:38`), but that module
cannot be imported together with this tree: `LemWeakBckwdsPseudoCone.lean:139` and
`ConeLimitGenAlmostCone.lean:58` both declare `SplitStaticLimitGen.gaussianMeasure` (with
identical bodies). Once one copy is removed, `hCone := fun n =>
splitConeLimitStatementGen'_two_proved n` closes it.
* `centredBlowDownSubseqEntropy_of_childrenWA`: the blow-down consumer takes the threaded
  lemma and feeds it the `hWA` of its own premise.
* `centredSplitStaticEntropyLimit_of_flatDevelopment`: `hLim` over A's three FlatCore
  leaves, the cone engine and the threaded flat-development child.
-/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.HamiltonChart

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Lem_weak_bckwds_pseudo` at the working-assumption stage `Δ = 2`**: the frozen
`LemWeakBckwdsPseudoStatement` under the premise `WorkingAssumptionStatement E 2`, which
its consumers carry (source line 7152). -/
def LemWeakBckwdsPseudoWAStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  WorkingAssumptionStatement.{u} E 2 → LemWeakBckwdsPseudoStatement.{u} E

/-- The frozen lemma gives the threaded one. -/
theorem lemWeakBckwdsPseudoWA_of_frozen (h : LemWeakBckwdsPseudoStatement.{u} E) :
    LemWeakBckwdsPseudoWAStatement.{u} E := fun _ => h

/-- **Child (analytic, Lane C): the flat development at the stage `Δ = 2`** (Bamler III,
lines 7183–7298). `WeakBckwdsFlatDevelopmentStatement` under the premise
`WorkingAssumptionStatement E 2`.

*Why true.* It is weaker than `WeakBckwdsFlatDevelopmentStatement` (see its docstring):
the source's `𝔽`-limit, which exists by `Thm_limit_from_almost_cone` given the working
assumption at `Δ = 2`, realises the cone limit; Claims `Cl_x_p_i_existence` and
`Cl_x_pp_no_expansion` give `x''∞` in a sector, and Perelman pseudolocality with (v)
makes the time-`Tᵢ` charts converge to an isometric embedding of that component into
`ℝⁿ`. -/
def WeakBckwdsFlatDevelopmentWAStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  WorkingAssumptionStatement.{u} E 2 → WeakBckwdsFlatDevelopmentStatement.{u} E

/-- **`Lem_weak_bckwds_pseudo` at `Δ = 2`, over the cone engine and the flat-development
child.** The cone engine (Theorem 15.80 `Gen′` at `(n - 2, 1, 2)`) is proved in
`ConeLimitGenProved.lean`, which cannot be co-imported yet (module docstring); the
arc-length circle is proved. -/
theorem lemWeakBckwdsPseudoWA_of_flatDevelopment
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hDev : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    LemWeakBckwdsPseudoWAStatement.{u} E := fun hWA =>
  lemWeakBckwdsPseudo_of_flatDevelopment hWA hCone (hDev hWA)
    RicciFlow.Analysis.Manifold.arcLengthCircleStatement

/-- **The blow-down child, subsequence form, over the threaded lemma**: as
`centredBlowDownSubseqEntropy_of_children`, with the working assumption taken from the
statement's own premise. -/
theorem centredBlowDownSubseqEntropy_of_childrenWA
    (hWeak : LemWeakBckwdsPseudoWAStatement.{u} E)
    (hCharts : CentredBlowDownChartsStatement.{u} E) :
    CentredBlowDownSubseqEntropyStatement.{u} E := by
  intro hdim hWA
  exact centredBlowDownSubseqEntropy_of_children (hWeak hWA) hCharts hdim hWA

/-- **`hLim` (`CentredSplitStaticEntropyLimitStatement`) over the three open FlatCore
leaves (Lane A), the cone engine (proved, not yet co-importable) and the threaded
flat-development child (Lane C).** As
`centredSplitStaticEntropyLimit_closed_v2`, with `Lem_weak_bckwds_pseudo` replaced by its
threaded form. -/
theorem centredSplitStaticEntropyLimit_of_flatDevelopment
    (hHarn : CentredChartKernelHarnackStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hDev : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
  have hCore : CentredFlatCoreStatement.{u} E := centredFlatCore_closed_v2 hHarn hA1 hLapBd
  have hBlow : CentredBlowDownEntropyStatement.{u} E :=
    centredBlowDownEntropy_of_subseq
      (centredBlowDownSubseqEntropy_of_childrenWA
        (lemWeakBckwdsPseudoWA_of_flatDevelopment hCone hDev)
        (centredBlowDownCharts_of_core hCore))
  have hJ : ChartCurvDerivJetBoundStatement.{u} E := chartCurvDerivJetBound E
  have hInt : CentredForwardInteriorShiStatement.{u} E :=
    centredForwardInteriorShi_of_jet_ball hJ centredPastChartBall
  exact centredSplitStaticEntropyLimit_of_children
    (centredSplitStaticLimit_of_shifted_children (centredSplitStaticPastFiberLimit''_of_flatCore
      hCore) hInt centredForwardCompactness hBlow) hBlow

/-- **`hLim` in dimension four**, over the same four leaves. -/
theorem centredSplitStaticEntropyLimit_four_of_flatDevelopment
    (hHarn : CentredChartKernelHarnackStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hA1 : CentredPastFlatLimitChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hLapBd : CentredPolePastLaplacianBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hCone : ∀ n : ℕ,
      SplitConeLimitStatementGen'.{0} (EuclideanSpace ℝ (Fin 4)) n (n - 2) 1 2)
    (hDev : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_of_flatDevelopment hHarn hA1 hLapBd hCone hDev

end RicciFlow.Bamler.Structure
