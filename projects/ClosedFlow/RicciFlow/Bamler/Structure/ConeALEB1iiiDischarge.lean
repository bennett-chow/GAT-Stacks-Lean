/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeALEBoxesSweep
import RicciFlow.Bamler.Structure.RegularStarBoxRoomLebesgueProof

/-! # ConeALE input #7′ with B1-iii discharged (J484)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806).
B1-iii `NashRowLimitCurvatureRadiusFloorStatement'` is proved unconditionally
(`nashRowLimitCurvatureRadiusFloor'_proved`, J476, `RegularStarBoxRoomLebesgueProof.lean`).
Add-only siblings of its ConeALE-level consumers with the hypothesis `hiii` discharged:

* `nashRowStarCover'_euclidean_of_spine`: `hstar` (`NashRowStarCoverStatement'`, `E = ℝⁿ`,
  every `n`) over the spine leaves A and `hDevWA` only; sibling of
  `nashRowStarCover'_euclidean_of_spine_B1iii`. A conclusion here, never a hypothesis.
* `bamStruct_thm_2_16'_coneALE_B1iii`: ConeALE input #7′ (`bamStruct_thm_2_16_Statement'`), the
  binders of `bamStruct_thm_2_16'_coneALE` minus `hiii`.

The older `_of_B1iii` / `_of_sweepOne_B1iii` closers of boxes 2.18 and 2.18(e)
(`NashRowStarCoverSmallRadius.lean`) get no sibling: they derive `NashTransferCoreStatement'`
from `hstar` (`nashTransferCore'_of_rowStarCover_sweep`), and `bamStruct_thm_2_18_coneALE`,
`bamStruct_thm_2_18e_coneALE` already bind no `hiii`.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy

/-- **`hstar` (`E = ℝⁿ`, every `n`) over the spine leaves A and `hDevWA` only**:
`nashRowStarCover'_euclidean_of_spine_B1iii` with B1-iii `nashRowLimitCurvatureRadiusFloor'_proved`.
-/
theorem nashRowStarCover'_euclidean_of_spine
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  nashRowStarCover'_euclidean_of_spine_B1iii hA hDevWA
    (fun _ _ => nashRowLimitCurvatureRadiusFloor'_proved)

/-- **ConeALE input #7′, `bamStruct_thm_2_16_Statement'`, with B1-iii proved.**
`bamStruct_thm_2_16'_coneALE` with `hiii := nashRowLimitCurvatureRadiusFloor'_proved`; the other
binders are those of `bamStruct_thm_2_16'_coneALE`, unchanged. -/
theorem bamStruct_thm_2_16'_coneALE_B1iii
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hG : Box216BridgeGlobalChartStatement) (hM : Box216BridgeStaticModelStatement)
    (hR : Box216BridgeRegularStarStatement)
    (h216W : Box216StarWindowStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229b : Box216VolumeBoundsStatement) (h229d : Box216ProductTopologyStatement)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hTW : RowBridgeStarTransportOnStatement)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement' :=
  bamStruct_thm_2_16'_coneALE hA hDevWA (fun _ _ => nashRowLimitCurvatureRadiusFloor'_proved)
    hvol hEnergy h1560S h1560X hG hM hR h216W hR1 hR2 h222' h229b h229d hW hTW hRT hib hdiam
    hRem hExt h246

end RicciFlow.Bamler.Structure
