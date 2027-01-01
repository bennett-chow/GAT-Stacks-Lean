/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreClosed
import RicciFlow.Bamler.Structure.CentredChartJetComparisonProof
import RicciFlow.Bamler.Structure.ForwardWindowHamiltonProof
import RicciFlow.Bamler.Structure.CentredChartKernelFloorProof
import RicciFlow.Bamler.Structure.CentredChartPoleMassProof
import RicciFlow.Bamler.Structure.CentredForwardCompactnessProof

/-! # The flat core and `hLim`, v2: over the true open leaves only

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7150). This file supersedes v1 (`CentredFlatCoreClosed.lean`), which took the
false unprimed `CentredChartJetComparisonStatement`. v2 uses only the composite
`centredFlatCore_closed_of_splittingL2` from v1, and feeds it the splitting chart `L²` decay
through the primed route `centredSplittingChartL2Decay_of_children'` (row regularity on the
window).

## Proved leaves discharged here (beyond those listed in v1)

* `centredChartJetComparison'` (primed, with row regularity);
* `forwardWindowShi` (via `forwardWindowHamilton`);
* `centredChartPoleMass` (kernel-floor child);
* `centredForwardCompactness`.

## Open leaves (the only hypotheses)

* `CentredChartKernelHarnackStatement` (`CentredChartKernelFloorProof.lean:100`; A, in flight);
* `CentredPastFlatLimitChartsStatement` (A1, `CentredFlatCoreKidsProof.lean:127`; A, in flight);
* `CentredPolePastLaplacianBoundStatement` (A2d-bound, `CentredFlatCoreGramPoleProof.lean:256`;
  A, in flight);
* `LemWeakBckwdsPseudoStatement` (`LemWeakBckwdsPseudo.lean:88`; C), for `hLim` only.

Each leaf with pointwise conclusions carries a row-regularity binder covering its window.
No `hCharts`, Prop 17.3, Cor 17.2 frontier, Nash-transfer or all-`Δ` binder appears.
-/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.HamiltonChart

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`CentredFlatCoreStatement`, v2**, over the chart kernel Harnack leaf, A1 and the pole
Laplacian bound. -/
theorem centredFlatCore_closed_v2
    (hHarn : CentredChartKernelHarnackStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E) :
    CentredFlatCoreStatement.{u} E :=
  centredFlatCore_closed_of_splittingL2 forwardWindowShi
    (centredSplittingChartL2Decay_of_children'
      (centredChartKernelFloor_of_children centredChartPoleMass hHarn)
      centredChartJetComparison')
    hA1 hLapBd

/-- **`hLim` (`CentredSplitStaticEntropyLimitStatement`), v2**, over the three open FlatCore
leaves and `Lem_weak_bckwds_pseudo`. -/
theorem centredSplitStaticEntropyLimit_closed_v2
    (hHarn : CentredChartKernelHarnackStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E)
    (hWeak : LemWeakBckwdsPseudoStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
  have hCore : CentredFlatCoreStatement.{u} E := centredFlatCore_closed_v2 hHarn hA1 hLapBd
  have hBlow : CentredBlowDownEntropyStatement.{u} E :=
    centredBlowDownEntropy_of_subseq
      (centredBlowDownSubseqEntropy_of_children hWeak (centredBlowDownCharts_of_core hCore))
  have hJ : ChartCurvDerivJetBoundStatement.{u} E := chartCurvDerivJetBound E
  have hInt : CentredForwardInteriorShiStatement.{u} E :=
    centredForwardInteriorShi_of_jet_ball hJ centredPastChartBall
  exact centredSplitStaticEntropyLimit_of_children
    (centredSplitStaticLimit_of_shifted_children (centredSplitStaticPastFiberLimit''_of_flatCore
      hCore) hInt centredForwardCompactness hBlow) hBlow

/-- **`hLim` in dimension four, v2.** -/
theorem centredSplitStaticEntropyLimit_four_closed_v2
    (hHarn : CentredChartKernelHarnackStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hA1 : CentredPastFlatLimitChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hLapBd : CentredPolePastLaplacianBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hWeak : LemWeakBckwdsPseudoStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_closed_v2 hHarn hA1 hLapBd hWeak

end RicciFlow.Bamler.Structure
