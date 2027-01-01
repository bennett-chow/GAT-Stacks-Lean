/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplittingL2Proof
import RicciFlow.Bamler.Structure.CentredFlatWindowLocalGeometryProof
import RicciFlow.Bamler.Structure.CentredPolePStarLinearBoundProof
import RicciFlow.Bamler.Structure.ForwardWindowCompactnessProof
import RicciFlow.Bamler.Structure.CentredBlowDownEntropyProof
import RicciFlow.Bamler.Structure.CentredPastChartBallT2
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundClosed

/-! # The flat core (and `hLim`) over exactly the open leaves

**v1, superseded by v2 once `CentredChartJetComparisonStatement'` lands; do not cite.**
v1 takes the unprimed `CentredChartJetComparisonStatement`, which is false as stated (no row
regularity on the window), so on that route these theorems are vacuous. `hLim` at `n = 4` is
not counted as closed over true leaves until v2.

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7150). Composition only: every proved node of the FlatCore subtree is
discharged, so the closed theorems take only the leaves that are still open.

## Proved nodes discharged here

* `forwardWindowCompactness` (with `forwardFlatCharts_of_children`);
* `centredPolePStarLinearBound`, hence `centredPolePStarCoordBound_of_linear`;
* `centredFlatWindowLocalGeometry'`, with `centredChartWindowPStar_of_localGeometry'` and
  `centredChartWindowPStarLinear_of_localGeometry'`;
* `centredChartImageL2Bound_of_children`, the jet bounds `centredForwardJointJetBounds_of_L2`
  (C1a) and `centredPastSliceJetBounds_of_children` (A2a);
* `centredForwardHeatDefect_of_jetBounds` (C1c), `centredForwardLinearGrowth_of_children` (C1b),
  `centredForwardCoordinateLimit_of_children`, `centredForwardCoordinates_of_limit`;
* the `L²` trio `centredPastSliceHessianL2Decay_of_splittingL2`,
  `centredPastSliceGramL2Decay_of_splittingL2`, `centredPolePastLaplacianDecay_of_splittingL2`,
  over `centredSplittingChartL2Decay_of_children`;
* `centredPastSliceHessianDecay_of_children`, `centredPastSliceGram_of_children`,
  `centredPastPoleValue_of_children`, `centredPastLinearCoordinates_of_children`,
  `centredPastFlatCharts_of_children`, `centredFlatCore_of_children`;
* for `hLim`: `centredBlowDownCharts_of_core`, `centredBlowDownSubseqEntropy_of_children`,
  `centredBlowDownEntropy_of_subseq`, `centredSplitStaticPastFiberLimit''_of_flatCore`,
  `chartCurvDerivJetBound`, `centredPastChartBall`, `centredForwardInteriorShi_of_jet_ball`,
  `centredSplitStaticLimit_of_shifted_children`, `centredSplitStaticEntropyLimit_of_children`.

## Open leaves (the only hypotheses)

FlatCore (`centredFlatCore_closed`):

* `ForwardWindowShiStatement` (`ForwardFlatChartsProof.lean:139`): open, in flight;
* `CentredChartKernelFloorStatement` (`CentredFlatCoreSplittingL2Proof.lean:89`): open, in
  flight;
* `CentredChartJetComparisonStatement` (`CentredFlatCoreSplittingL2Proof.lean:125`): the
  UNPRIMED statement, used because the primed sibling `CentredChartJetComparisonStatement'`
  (`CentredChartJetComparisonPrime.lean:77`) had no build evidence when this file was written.
  The unprimed statement is OFF-ROUTE: it is false as stated (see the docstring of the primed
  sibling). `centredFlatCore_closed_of_splittingL2` isolates the dependence, so swapping in
  `centredSplittingChartL2Decay_of_children'` is a one-line change;
* `CentredPastFlatLimitChartsStatement` (A1, `CentredFlatCoreKidsProof.lean:127`): open;
* `CentredPolePastLaplacianBoundStatement` (A2d-bound, `CentredFlatCoreGramPoleProof.lean:256`):
  open, no producer in the tree.

`hLim` (`centredSplitStaticEntropyLimit_closed`), additionally:

* `CentredForwardCompactnessStatement` (`CentredForwardExtensionShiftedProof.lean:168`): open,
  no producer;
* `LemWeakBckwdsPseudoStatement` (`LemWeakBckwdsPseudo.lean:88`): open here (its producers rest
  on `SplitConeLimitStatementGen'` and further children).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, Nash-transfer or all-`Δ` binder appears.
-/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.HamiltonChart

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The flat core over the forward Shi leaf, the splitting chart `L²` decay, A1 and the pole
Laplacian bound.** Every other node of the FlatCore subtree is proved. -/
theorem centredFlatCore_closed_of_splittingL2
    (hShi : ForwardWindowShiStatement.{u} E)
    (hSL2 : CentredSplittingChartL2DecayStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E) :
    CentredFlatCoreStatement.{u} E := by
  have hFF : ForwardFlatChartsStatement.{u} E :=
    forwardFlatCharts_of_children hShi forwardWindowCompactness
  have hLG' : CentredFlatWindowLocalGeometryStatement'.{u} E := centredFlatWindowLocalGeometry'
  have hPL : CentredPolePStarLinearBoundStatement.{u} E := centredPolePStarLinearBound
  have hImg : CentredChartImageL2BoundStatement.{u} E :=
    centredChartImageL2Bound_of_children (centredPolePStarCoordBound_of_linear hPL)
      (centredChartWindowPStar_of_localGeometry' hLG')
  have hJJ : CentredForwardJointJetBoundsStatement.{u} E :=
    centredForwardJointJetBounds_of_L2 hImg
  have hHD : CentredForwardHeatDefectStatement.{u} E := centredForwardHeatDefect_of_jetBounds hJJ
  have hGrow : CentredForwardLinearGrowthStatement.{u} E :=
    centredForwardLinearGrowth_of_children hPL
      (centredChartWindowPStarLinear_of_localGeometry' hLG')
  have hJB : CentredPastSliceJetBoundsStatement.{u} E :=
    centredPastSliceJetBounds_of_children hFF hImg
  have hHess : CentredPastSliceHessianDecayStatement.{u} E :=
    centredPastSliceHessianDecay_of_children hJB
      (centredPastSliceHessianL2Decay_of_splittingL2 hFF hJJ hSL2)
  have hGram : CentredPastSliceGramStatement.{u} E :=
    centredPastSliceGram_of_children hJB (centredPastSliceGramL2Decay_of_splittingL2 hFF hJJ hSL2)
  have hPole : CentredPastPoleValueStatement.{u} E :=
    centredPastPoleValue_of_children hLapBd
      (centredPolePastLaplacianDecay_of_splittingL2 hA1 hFF hJJ hHD hSL2)
  have hLin : CentredPastLinearCoordinatesStatement.{u} E :=
    centredPastLinearCoordinates_of_children hJB hHess hGram hPole
  exact centredFlatCore_of_children (centredPastFlatCharts_of_children hA1 hLin) hFF
    (centredForwardCoordinates_of_limit (centredForwardCoordinateLimit_of_children hJJ hGrow hHD))

/-- **`CentredFlatCoreStatement` over exactly the open leaves**: the forward window Shi
estimate, the chart kernel floor, the (unprimed, off-route) chart jet comparison, the past flat
limit charts A1 and the pole Laplacian bound. -/
theorem centredFlatCore_closed
    (hShi : ForwardWindowShiStatement.{u} E)
    (hFloor : CentredChartKernelFloorStatement.{u} E)
    (hJet : CentredChartJetComparisonStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E) :
    CentredFlatCoreStatement.{u} E :=
  centredFlatCore_closed_of_splittingL2 hShi (centredSplittingChartL2Decay_of_children hFloor hJet)
    hA1 hLapBd

/-- **`hLim` (`CentredSplitStaticEntropyLimitStatement`) over the flat-core leaves, the
forward compactness child and `Lem_weak_bckwds_pseudo`.** -/
theorem centredSplitStaticEntropyLimit_closed
    (hShi : ForwardWindowShiStatement.{u} E)
    (hFloor : CentredChartKernelFloorStatement.{u} E)
    (hJet : CentredChartJetComparisonStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E)
    (hAA : CentredForwardCompactnessStatement.{u} E)
    (hWeak : LemWeakBckwdsPseudoStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E := by
  have hCore : CentredFlatCoreStatement.{u} E :=
    centredFlatCore_closed hShi hFloor hJet hA1 hLapBd
  have hBlow : CentredBlowDownEntropyStatement.{u} E :=
    centredBlowDownEntropy_of_subseq
      (centredBlowDownSubseqEntropy_of_children hWeak (centredBlowDownCharts_of_core hCore))
  have hJ : ChartCurvDerivJetBoundStatement.{u} E := chartCurvDerivJetBound E
  have hInt : CentredForwardInteriorShiStatement.{u} E :=
    centredForwardInteriorShi_of_jet_ball hJ centredPastChartBall
  exact centredSplitStaticEntropyLimit_of_children
    (centredSplitStaticLimit_of_shifted_children (centredSplitStaticPastFiberLimit''_of_flatCore
      hCore) hInt hAA hBlow) hBlow

/-- **`hLim` in dimension four** over the same open leaves. -/
theorem centredSplitStaticEntropyLimit_four_closed
    (hShi : ForwardWindowShiStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hFloor : CentredChartKernelFloorStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hJet : CentredChartJetComparisonStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hA1 : CentredPastFlatLimitChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hLapBd : CentredPolePastLaplacianBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hAA : CentredForwardCompactnessStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hWeak : LemWeakBckwdsPseudoStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_closed hShi hFloor hJet hA1 hLapBd hAA hWeak

end RicciFlow.Bamler.Structure
