/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOffStratumFrequentRadiusChildrenProof
import RicciFlow.Bamler.Structure.NashRowPoleTemplateCoverOrdProof
import RicciFlow.Bamler.Structure.Lem1527RegularStarProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopChartRealizationProof
import RicciFlow.Bamler.Structure.SpineSweepTwo

/-! # Glue: B2, B, `hstar` and the boxes 2.16′, 2.18, 2.18(e) over child B1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_cover_sublevel_tdrrm` (l.4931–4945)
and `Cl_rrm_RRstar_conv` (l.4764–4806).

* **B2** `NashRowRadiusSublevelCoverOfUpperStatement'` is proved from U1 `nashRowStratumCover'`
  and U2 `nashRowOffStratumRadius'` (both hypothesis-free).
* **B** `NashRowOriginalRadiusSublevelCoverStatement'` rests on child B1
  `NashRowOriginalRadiusSmallScaleUpperStatement'` alone.
* **`hstar`** `NashRowStarCoverStatement'` (`E = ℝⁿ`, every `n`) rests on B1 and the spine leaves
  A (`CentredPastFlatChartsStatementGen`) and `hDevWA`; spine leaf C is the proved
  `centredForwardCoordinatesGen_spineLeaf`.
* The box closers `bamStruct_thm_2_16'_of_sweep'''`, `bamStruct_thm_2_18_of_sweep` and
  `bamStruct_thm_2_18e_of_sweep` with `hstar` discharged this way (and, for 2.18 / 2.18(e),
  `hreal` discharged by the proved `thm1569PoleTopChartRealization`), both over the leaves A,
  `hDevWA` and over the J165 bundle `SpineSweepTwoLeavesAt`.
-/

universe u uE

namespace RicciFlow.Bamler.Structure

section Cover

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child B2, proved** (`Prop_cover_sublevel_tdrrm`): U1 and U2 are hypothesis-free. -/
theorem nashRowRadiusSublevelCoverOfUpper' :
    NashRowRadiusSublevelCoverOfUpperStatement'.{u} E :=
  nashRowRadiusSublevelCoverOfUpper'_of_children nashRowStratumCover' nashRowOffStratumRadius'

/-- **Child B over child B1 alone** (B2 proved). -/
theorem nashRowOriginalRadiusSublevelCover'_of_B1
    (hB1 : NashRowOriginalRadiusSmallScaleUpperStatement'.{u} E) :
    NashRowOriginalRadiusSublevelCoverStatement'.{u} E :=
  nashRowOriginalRadiusSublevelCover'_of_children hB1 nashRowRadiusSublevelCoverOfUpper'

end Cover

/-- **`hstar` (`E = ℝⁿ`, every `n`) over the spine leaves A, `hDevWA` and child B1**; spine
leaf C and child B2 are proved. -/
theorem nashRowStarCover'_euclidean_of_B1
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hB1 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSmallScaleUpperStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  nashRowStarCover'_euclidean_of_spineLeaves_upper hA centredForwardCoordinatesGen_spineLeaf
    hDevWA hB1 (fun _ _ => nashRowRadiusSublevelCoverOfUpper')

/-- **`hstar` over the J165 spine bundle and child B1.** -/
theorem nashRowStarCover'_euclidean_of_sweepTwo_B1
    (h : ∀ n : ℕ, 2 ≤ n → SpineSweepTwoLeavesAt.{0} n)
    (hB1 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSmallScaleUpperStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  nashRowStarCover'_euclidean_of_B1 (fun n hn => (h n hn).pastFlatCharts)
    (fun n hn => (h n hn).devWA) hB1

/-- **ConeALE box #1′ over child B1.** `bamStruct_thm_2_16'_of_sweep'''` with `hstar` from
`nashRowStarCover'_euclidean_of_B1`; all other binders unchanged. -/
theorem bamStruct_thm_2_16'_of_B1
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hB1 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSmallScaleUpperStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hG : Box216BridgeGlobalChartStatement) (hM : Box216BridgeStaticModelStatement)
    (hR : Box216BridgeRegularStarStatement)
    (hFinStar : Box216FiniteStarStatement)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement' :=
  bamStruct_thm_2_16'_of_sweep''' hA hDevWA (nashRowStarCover'_euclidean_of_B1 hA hDevWA hB1)
    hvol hEnergy hFinBridge h1560S h1560X hG hM hR hFinStar h222' h229b h229d hMink hRem hExt
    h246

/-- **ConeALE box #5 over child B1.** `bamStruct_thm_2_18_of_sweep` with `hstar` from
`nashRowStarCover'_euclidean_of_B1` and `hreal` from `thm1569PoleTopChartRealization` (J124). -/
theorem bamStruct_thm_2_18_of_B1
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hB1 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSmallScaleUpperStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMeas : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement) :
    BamStructBoxes.bamStruct_thm_2_18_Statement :=
  bamStruct_thm_2_18_of_sweep hA hDevWA (nashRowStarCover'_euclidean_of_B1 hA hDevWA hB1)
    (fun _ _ => thm1569PoleTopChartRealization _) hT hS hK hP hcut hmass hMap hPot hMeas hKer
    hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat

/-- **ConeALE box #7 over child B1.** `bamStruct_thm_2_18e_of_sweep` with `hstar` and `hreal`
discharged as in `bamStruct_thm_2_18_of_B1`. -/
theorem bamStruct_thm_2_18e_of_B1
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hB1 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSmallScaleUpperStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMap : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMapStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hPot : ∀ (n : ℕ) [NeZero n],
      Thm1569DilationPotentialStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMeas : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorFlowMeasurableStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hKer : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorKernelScalingStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hVol : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorVolumeTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement)
    (hex : Box218TFExistsStatement) (hTFcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hSt : Box218ScalarTightStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  bamStruct_thm_2_18e_of_sweep hA hDevWA (nashRowStarCover'_euclidean_of_B1 hA hDevWA hB1)
    (fun _ _ => thm1569PoleTopChartRealization _) hT hS hK hP hcut hmass hMap hPot hMeas hKer
    hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat hex hTFcone hiso hD hF hSt

end RicciFlow.Bamler.Structure
