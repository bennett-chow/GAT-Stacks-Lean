/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeALEBoxesSweep
import RicciFlow.Bamler.Structure.WindowChartOrbitLocalProof
import RicciFlow.Bamler.Structure.Thm1569FlowBoxForwardMetricLeProved
import RicciFlow.Bamler.Structure.Thm1569SurvivorFlowMeasurableProof
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnWindowSpatialModulusSplit
import RicciFlow.Bamler.Structure.NoncollapsedStarCoverTransportProof
import RicciFlow.Bamler.Structure.NoncollapsedStarCoverRescaleProof
import RicciFlow.Bamler.Structure.MetricFlowRescaleStarProof
import RicciFlow.Bamler.Structure.MetricFlowRescaleChartConjugateSplit
import RicciFlow.Bamler.Structure.RowRescaleSliceIsoValProof
import RicciFlow.Bamler.Structure.Box218ChartScalarCaptureSplit
import RicciFlow.Bamler.Structure.IsolatedOrbifoldAlmostFlatClose

/-! # Boxes 2.18 and 2.18(e): assembly sweep (job J554, 2026-12-09)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (ConeALE inputs #9, #10).
Composition only; no new mathematics. Every hypothesis of `bamStruct_thm_2_18_coneALE`
(`ConeALEBoxesSweep.lean`) that already follows from EXISTING proved theorems is discharged:

* `hA` by `centredPastFlatChartsGen` (`WindowChartOrbitLocalProof`);
* `hMetricLe` by `thm1569FlowBoxForwardMetricLe'_proved` (J547);
* `hE2` by `riemannianEDistLocallyNonexpandingOfMetricLe`;
* `hMeas` by `thm1569SurvivorFlowMeasurable'` (J548);
* `hR1` by `noncollapsedRFLimitRescaleExists`;
* `hW` by `limitRowSlabLimitOnStarCover`; `hTW` by `rowBridgeStarTransportOn`;
* `hRT` by `noncollapsedSpacetimeStarCoverRescaleTransport_assembled` below;
* `hnonneg` over `hDevWA` (already a binder) by `box218ScalarNonneg_of_thm25` and Theorem 2.5
  from the spine;
* `hflat` over `hDevWA` and `hrigid` (both binders) by `box218FlatOfScalarZero_of_nonneg_rigid`.

## Remaining open hypotheses (best existing closer; its open leaves)

* `hDevWA`: spine; hDevWA leaves (S2 scout, sibling jobs).
* `hT` `Thm1569TensorStatement`: no closer; needs a non-`hessTensorAt` restatement (guarded).
* `hS` `Thm1569ScalarStatement`, `hK` `Thm1569KernelStatement`, `hP` `Thm1569StructureStatement`:
  no closer.
* `hcut` `Thm1569LimitCutoffStatement'`, `hMap` `Thm1569SurvivorFlowMapStatement'`, `hPot`
  `Thm1569DilationPotentialStatement'`, `hVol` `Thm1569SurvivorVolumeTransportStatement'`,
  `hEnd` `Thm1569EndpointLimitStatement'`: no closer.
* `hKer` `Thm1569SurvivorKernelScalingStatement'`: no closer (J552 running).
* `h218W` `Box218SolitonWindowStatement`: no closer.
* `hR2` `NoncollapsedRFLimitRescaleTransportStatement`: no closer (the only other route to
  `Box218SolitonFiniteStatement`, `box218SolitonFinite_of_shared`, needs
  `Box218SolitonRescaleStatement`, closed only over the parabolic rescale, i.e. over `hR2`).
* `hib` `SingularSliceTimeTransportStatement`, `hdiam` `SingularSlicePStarDiamStatement`: no
  closer (every `Box218MinkowskiStatement` closer takes both or `SingularSliceMinkowskiStatement`,
  which is closed only over `hdiam` and a cover over `hib`).
* `hstruct` `Box218RegularStructureStatement`, `htan` `Box218TangentConeStatement`, `hchart`
  `Box218OrbifoldChartStatement`: no closer.
* `hrigid` `Box218ConeOfScalarZeroStatement`: `box218ConeOfScalarZero_of_openChildren` over
  (R1) ✓ here, (R2) `Box218ShrinkerPotentialStatement` (⇐ RowNashTendsto (Thm 2.14 (N2)) +
  (F-a)), (R4) `Box218ConeRadialPotentialStatement`, (R6a) `Box218ConeDilationStatement`,
  (R6b) `Box218ConeOfDilationStatement`.
* 2.18(e) only: `hex` `Box218TFExistsStatement`, `hTFcone` `Box218TFStaticConeStatement`, `hiso`
  `Box218TFSliceIsoStatement`, `hD` `TFDiagonalRowsScalarL1Statement`, `hF`
  `RowScalarL1ScalarFlatStatement`, `hSt` `Box218ScalarTightStatement`: no closer.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **`hA` of box 2.18, PROVED**: spine leaf A in every dimension `n ≥ 2`
(`centredPastFlatChartsGen`). -/
theorem centredPastFlatChartsGen_euclidean_proved :
    ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n :=
  fun _ _ => centredPastFlatChartsGen

/-- **`hMetricLe` of box 2.18, PROVED** at `Δ = 4` in every dimension
(`thm1569FlowBoxForwardMetricLe'_proved`, J547). -/
theorem thm1569FlowBoxForwardMetricLe'_four_proved :
    ∀ (n : ℕ) [NeZero n],
      Thm1569FlowBoxForwardMetricLeStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569FlowBoxForwardMetricLe'_proved (EuclideanSpace ℝ (Fin n))

/-- **`hMeas` of box 2.18, PROVED** at `Δ = 4` in every dimension
(`thm1569SurvivorFlowMeasurable'`, J548). -/
theorem thm1569SurvivorFlowMeasurable'_four_proved :
    ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569SurvivorFlowMeasurable' (EuclideanSpace ℝ (Fin n))

/-- **`hRT` of box 2.18, PROVED**: (RT-a) `noncollapsedStarCoverToRescale` and (RT-b) over
`metricFlowRescaleStarNeighborhood` and the regular part over `metricFlowRescaleChart`. -/
theorem noncollapsedSpacetimeStarCoverRescaleTransport_assembled :
    NoncollapsedSpacetimeStarCoverRescaleTransportStatement :=
  noncollapsedSpacetimeStarCoverRescaleTransport_of_children noncollapsedStarCoverToRescale
    (metricFlowStarCoverRescale_of_children metricFlowRescaleStarNeighborhood
      (metricFlowRescaleRegular_of_chart metricFlowRescaleChart))

/-- **`hnonneg` (R1) of box 2.18 over `hDevWA` alone**: Theorem 2.5 from the spine (A proved,
C proved) and `box218ScalarNonneg_of_thm25`. -/
theorem box218ScalarNonneg_of_devWA
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    Box218ScalarNonnegStatement :=
  box218ScalarNonneg_of_thm25
    (bamStruct_thm_2_5_coneALE centredPastFlatChartsGen_euclidean_proved hDevWA)

/-- **`hflat` of box 2.18 over `hDevWA` and `hrigid` alone**
(`box218FlatOfScalarZero_of_nonneg_rigid`, (R1) from `box218ScalarNonneg_of_devWA`). -/
theorem box218FlatOfScalarZero_of_devWA_rigid
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hrigid : Box218ConeOfScalarZeroStatement) : Box218FlatOfScalarZeroStatement :=
  box218FlatOfScalarZero_of_nonneg_rigid (box218ScalarNonneg_of_devWA hDevWA) hrigid

/-- **ConeALE input #9, `bamStruct_thm_2_18`, over its genuinely open hypotheses only.**
`bamStruct_thm_2_18_coneALE` with `hA`, `hMetricLe`, `hE2`, `hMeas`, `hR1`, `hW`, `hTW`, `hRT`
discharged by proved theorems and `hnonneg`, `hflat` by the closers above. The 19 binders are
the open hypotheses listed in the module docstring. -/
theorem bamStruct_thm_2_18_coneALE'
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h218W : Box218SolitonWindowStatement)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hstruct : Box218RegularStructureStatement) (htan : Box218TangentConeStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) (hchart : Box218OrbifoldChartStatement) :
    BamStructBoxes.bamStruct_thm_2_18_Statement :=
  bamStruct_thm_2_18_coneALE centredPastFlatChartsGen_euclidean_proved hDevWA hT hS hK hP hcut
    thm1569FlowBoxForwardMetricLe'_four_proved riemannianEDistLocallyNonexpandingOfMetricLe hMap
    hPot thm1569SurvivorFlowMeasurable'_four_proved hKer hVol hEnd h218W
    noncollapsedRFLimitRescaleExists hR2 limitRowSlabLimitOnStarCover rowBridgeStarTransportOn
    noncollapsedSpacetimeStarCoverRescaleTransport_assembled hib hdiam hstruct htan
    (box218ScalarNonneg_of_devWA hDevWA) hrigid hchart
    (box218FlatOfScalarZero_of_devWA_rigid hDevWA hrigid)

/-- **ConeALE input #10, `bamStruct_thm_2_18e`, over its genuinely open hypotheses only.** As
`bamStruct_thm_2_18_coneALE'`, plus the tangent-flow children `hex`, `hTFcone`, `hiso` and the
TF scalar-zero children `hD`, `hF`, `hSt` (none has a closer); 25 binders. -/
theorem bamStruct_thm_2_18e_coneALE'
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h218W : Box218SolitonWindowStatement)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hstruct : Box218RegularStructureStatement) (htan : Box218TangentConeStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) (hchart : Box218OrbifoldChartStatement)
    (hex : Box218TFExistsStatement) (hTFcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hSt : Box218ScalarTightStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  bamStruct_thm_2_18e_coneALE centredPastFlatChartsGen_euclidean_proved hDevWA hT hS hK hP hcut
    thm1569FlowBoxForwardMetricLe'_four_proved riemannianEDistLocallyNonexpandingOfMetricLe hMap
    hPot thm1569SurvivorFlowMeasurable'_four_proved hKer hVol hEnd h218W
    noncollapsedRFLimitRescaleExists hR2 limitRowSlabLimitOnStarCover rowBridgeStarTransportOn
    noncollapsedSpacetimeStarCoverRescaleTransport_assembled hib hdiam hstruct htan
    (box218ScalarNonneg_of_devWA hDevWA) hrigid hchart
    (box218FlatOfScalarZero_of_devWA_rigid hDevWA hrigid) hex hTFcone hiso hD hF hSt

end RicciFlow.Bamler.Structure
