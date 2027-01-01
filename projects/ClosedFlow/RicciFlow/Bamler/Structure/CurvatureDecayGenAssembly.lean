/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlatSegmentGenProof
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkRowCoordSupGenPort
import RicciFlow.Bamler.Structure.CentredWindowSliceLimitClosedGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelCarrierLocalGenProof
import RicciFlow.Bamler.Structure.CentredWindowLevelLiftLimitGenProof
import RicciFlow.Bamler.Structure.CentredWindowLevelSegmentLiftGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutSliceBoundedGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutLocalRebaseGenSplit
import RicciFlow.Bamler.Structure.Thm1550SliceChartBumpProof
import RicciFlow.Bamler.Structure.ParabolicShiftRegularIffProof
import RicciFlow.Bamler.Structure.CurvatureDecayGenLinesAssembly
import RicciFlow.Bamler.Structure.Thm1550TimeInvariantProof
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupGenPort
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkBallVolumeGenPort
import RicciFlow.Bamler.Structure.WindowFiberChainOrthonormalGenPort
import RicciFlow.Bamler.Structure.WindowFiberLinkMapGenPort
import RicciFlow.Bamler.Structure.CurvatureDecayGenSweep2

/-! # κ4-Gen and the general-`n` curvature decay over one leaf (job J423)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7146; κ4 is the level-set survival of lines 7137–7144). Glue only, no new
mathematics: every step substitutes committed proved theorems into committed closers.

## κ4-Gen (`CentredLimitWindowLevelSurvivalStatementGen`)

`centredLimitWindowLevelSurvivalGen_of_segmentStepLeaves` (J394) with

* (SL-1) `centredWindowLevelSegmentStepGen_of_chartSegment` (J413) over the one open leaf
  `WindowChartLevelFlatSegmentStatement` (`CentredWindowLevelFlatSegmentGenProof.lean:85`);
* SR-3 time link `centredWindowTimeLinkGen` (J411, proved);
* M′ `centredWindowLevelComponentMeetGen` (J410, proved);
* LC `centredWindowLevelCarrierComponentGen_of_timeLink_bounded` (J405) over the time link and
  SB-A; SB-A ⇐ (`centredWindowLevelFlowOutSliceBoundedGen_of_children`) the local rebase ⇐
  (`centredWindowLevelFlowOutLocalRebaseGen_of_children`) SB-2 + time link; SB-2 ⇐
  (`centredWindowLevelSegmentLiftGen_of_children`) SL-1 + SL-2 `centredWindowLevelLiftLimitGen`
  (J394, proved) + time link.

## The 13 other fields of `CurvatureDecayGenLeaves`

`curvatureDecayGenLeaves_of_rest` (fills `window`, `volDensity`, `kernelDeriv`, `pairing`,
`greenZero`) with `baseChange` `centredPastBaseChangeTransportGen'`, `compact`
`limitRowThm1550SubseqCompactness`, `hessDimOne` `unitGradientHessianDimOne`, `timeInv`
`thm1550TimeInvariant`, `linkLip` `centredLimitWindowLinkTimeLipschitzGen`, `linkPort`
`centredLimitWindowLinkEarlyDriftOfStepCaptureGen`, `fiberClosed`
`centredLimitWindowFiberClosedGen`, `fiberCompact` `centredLimitWindowFiberCompactGen'`.

## Remaining hypotheses

Each theorem below takes exactly one hypothesis, `WindowChartLevelFlatSegmentStatement`
(`CentredWindowLevelFlatSegmentGenProof.lean:85`, child (P-a-1), open, job J419). No other
named Prop is an argument; `#print axioms` (check module `Checks/Coord/CoordJ423.lean`) lists only
`propext`, `Classical.choice`, `Quot.sound`. The frozen conclusions keep their own antecedents,
which are part of the statements, not inputs of these theorems: the decay and headline A have
`finrank E = n`, `2 ≤ n`, `WorkingAssumptionStatement E 2`, `CentredSplitRowsGen …`; κ4-Gen has
`NeZero (finrank E)`, `EpsRegCodimTwoDomainStatement E`, `finrank E = n`, `2 ≤ n` and its row data.
Circularity guard (J377): none of A-Gen, AC-L-Gen, AC-L-ii, ii-b, M-Gen, hLim-Gen, CSR, hstar,
B1, `NashRowOriginalRadius*`, SC, FX, WC1, WC2, PW-*, K′, D, D-K, K1 is an input. -/

set_option autoImplicit false
noncomputable section

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **κ4-Gen (`CentredLimitWindowLevelSurvivalStatementGen`) over
`WindowChartLevelFlatSegmentStatement` alone**, every `n`. SL-1 from the flat segment (J413),
SL-2, the time link, M′ and the carrier-component step LC are proved. -/
theorem centredLimitWindowLevelSurvivalGen_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  have h1 : CentredWindowLevelSegmentStepStatementGen.{u} E n :=
    centredWindowLevelSegmentStepGen_of_chartSegment hseg
  have hT : CentredWindowTimeLinkStatementGen.{u} E n := centredWindowTimeLinkGen n
  have hL : CentredWindowLevelSegmentLiftStatementGen.{u} E n :=
    centredWindowLevelSegmentLiftGen_of_children h1 centredWindowLevelLiftLimitGen hT
  have hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n :=
    centredWindowLevelFlowOutSliceBoundedGen_of_children
      (centredWindowLevelFlowOutLocalRebaseGen_of_children hL hT)
  centredLimitWindowLevelSurvivalGen_of_segmentStepLeaves h1 hT
    (centredWindowLevelComponentMeetGen n)
    (centredWindowLevelCarrierComponentGen_of_timeLink_bounded hT hA)

/-- **All 14 fields of `CurvatureDecayGenLeaves E n` over
`WindowChartLevelFlatSegmentStatement` alone**: 13 fields are proved theorems, `levelSurvival`
is `centredLimitWindowLevelSurvivalGen_of_chartSegment`. -/
theorem curvatureDecayGenLeaves_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CurvatureDecayGenLeaves.{u} E n :=
  curvatureDecayGenLeaves_of_rest centredPastBaseChangeTransportGen'
    (limitRowThm1550SubseqCompactness E (n - 2)) unitGradientHessianDimOne
    (thm1550TimeInvariant E (n - 2)) (centredLimitWindowLinkTimeLipschitzGen n)
    (centredLimitWindowLinkEarlyDriftOfStepCaptureGen n) centredLimitWindowFiberClosedGen
    (centredLimitWindowLevelSurvivalGen_of_chartSegment hseg)
    (centredLimitWindowFiberCompactGen' E n)

/-- **The general-`n` past curvature decay (`CentredPastCurvatureDecayStatementGen`) over
`WindowChartLevelFlatSegmentStatement` alone.** Remaining hypotheses: exactly
`WindowChartLevelFlatSegmentStatement` (`CentredWindowLevelFlatSegmentGenProof.lean:85`). -/
theorem centredPastCurvatureDecayGen_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CentredPastCurvatureDecayStatementGen.{u} E n :=
  (curvatureDecayGenLeaves_of_chartSegment hseg).decay

/-- **Headline A (`CentredPastFlatChartsStatementGen`, general `n`) over
`WindowChartLevelFlatSegmentStatement` alone.** Remaining hypotheses: exactly
`WindowChartLevelFlatSegmentStatement` (`CentredWindowLevelFlatSegmentGenProof.lean:85`). -/
theorem centredPastFlatChartsGen_of_chartSegment {n : ℕ}
    (hseg : WindowChartLevelFlatSegmentStatement.{u}) :
    CentredPastFlatChartsStatementGen.{u} E n :=
  (curvatureDecayGenLeaves_of_chartSegment hseg).pastFlatCharts

end RicciFlow.Bamler.Structure
