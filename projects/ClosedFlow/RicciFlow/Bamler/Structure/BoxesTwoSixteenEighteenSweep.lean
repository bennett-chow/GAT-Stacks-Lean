/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxesTwoSixteenEighteenRebind
import RicciFlow.Bamler.Structure.SpineOverThreeLeaves
import RicciFlow.Bamler.Structure.CentredForwardHeatDefectGenProof
import RicciFlow.Bamler.Structure.Thm1560RowBallChartTransferProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineRebind
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560WorldlinePStarProof
import RicciFlow.Bamler.Structure.Lem1527CutoffSmoothingWrapper
import RicciFlow.Bamler.Structure.Lem1527EtaCutoff
import RicciFlow.Bamler.Structure.Thm1569RowNashAnchorProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopRegularStarProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopSingularNullProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorTransportPrimeProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit
import RicciFlow.Bamler.Structure.NashSupportRowPrime
import RicciFlow.Bamler.Structure.NashEntropyConv
import RicciFlow.Bamler.Structure.NashSmallScalePrime
import RicciFlow.Bamler.Structure.NashNullAe
import RicciFlow.Bamler.Structure.NashRowPoleMass
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.Box218ChildrenProof
import RicciFlow.Bamler.Structure.Box218TangentFlowProof
import RicciFlow.Bamler.Structure.Box218TFRicciFlatProof
import RicciFlow.Bamler.Structure.TFScalarZeroSplit
import RicciFlow.Bamler.Structure.TFFDistZeroScalarFlatTransferProof

/-! # ConeALE boxes 2.16′, 2.18 and 2.18(e): assembly sweep (J105)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16 (l.711–735, proof
l.7535–7648) and Theorem 2.18 (l.746–772, proof l.7650–7664). Assembly glue only: every binder of
`bamStruct_thm_2_16'_of_openLeaves`, `bamStruct_thm_2_18_of_openLeaves` and
`bamStruct_thm_2_18e_of_openLeaves` (J37, `BoxesTwoSixteenEighteenRebind.lean`) that is proved
by committed theorems is discharged, and every binder that is only closed over children is
replaced by those children. No new statements.

Status of each J37 binder in the sweep:

* `hLimit`, `hCharts` (spine): replaced by spine leaf A `CentredPastFlatChartsStatementGen`
  (`hA`); leaf C is discharged by `centredForwardCoordinatesGen` (J61) through the
  `*_of_spineLeaves` closers (J50).
* `hDevWA` (spine): OPEN (the hDevWA leaves).
* `h1560W`: over `hstar` (`NashRowStarCoverStatement'`, J97) only, by
  `thm1560Worldline_four_of_massStar` (J101); its `hmass` is discharged by
  `thm1560BackwardCutoffMass_of_pStar` over the proved `thm1560LimitGaussianUpperPStar_closed`,
  `thm1560WorldlinePStar` and `thm1560CutoffTransportMoving_closed`.
* `h1527`: over `hvol` `Lem159bSmallSliceVolumeStatement` and `hpole`
  `Lem1527RegularBeforeTopStatement` (`lem1527_eta_r_on_RR`,
  `lem1527CutoffSmoothing_of_regularBeforeTop`), with CSR`(n, 4)` from the spine. Both OPEN.
* `hbig1`: discharged (`thm1528Cover_four`, J70/J78).
* `hN'` (`NashTransferCoreStatement'`): over `hstar` (`nashTransferCore'_of_children` with the
  proved entropy convergence, pole mass and small-scale lower bound).
* `hA` (`Thm1569SelfsimilarConstantStatement`): over `hreal`
  `Thm1569PoleTopChartRealizationStatement` (J90 child 2, OPEN), `hstar` and the spine, by
  `thm1569SelfsimilarConstant_of_pole` (J67), `thm1569PoleNashConvergence_of_singularNull` (J90),
  `thm1569PoleTopRadiusTransfer_of_nashTransferCore'`, `thm1569PoleTopSingularNull_of_csrThree`
  (J83).
* `hTr` (`Thm1569SurvivorTransportStatement'`): over its five OPEN leaves FlowMap′,
  DilationPotential′ (J71), FlowMeasurable′, KernelScaling′, VolumeTransport′ (J88).
* `htf` (`Box218TangentFlowStatement`): over TFExists, TFStaticCone, TFSliceIso and the TF
  scalar-zero children C2 `TFDiagonalRowsScalarL1Statement`, C3 `RowScalarL1ScalarFlatStatement`,
  C4 `Box218ScalarTightStatement` (all OPEN); TFRicciFlat by `box218TFRicciFlat_of_scalarZero`,
  C1 by `tfFDistZeroScalarFlatTransfer` (J58), Theorem 2.5 from the spine.
* `hcone`: over `Box218ScalarNonnegStatement`, `Box218ConeOfScalarZeroStatement` (OPEN).
* `horb`: over `Box218OrbifoldChartStatement` (Theorem 2.46, external) and
  `Box218FlatOfScalarZeroStatement` (OPEN).
* 2.16′ `hEnergy`, `hFinBridge`, `h1560S`, `h1560X`, `hG`, `hM`, `hR`, `hFinStar`, `h222'`,
  `h229b`, `h229d`, `hMink`, `hRem`, `hExt`, `h246`: OPEN (no producer at HEAD).
* 2.18 `hT`, `hS`, `hK`, `hP`, `hcut`, `hmass` (15.69′), `hEnd`, `hfin`, `hstruct`, `hmink`,
  `htan`: OPEN (no producer at HEAD).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

/-! ## Proved and reduced inputs -/

/-- **Theorem 15.60 cutoff mass (`hmass` of `thm1560Worldline_four_of_massStar`), proved**:
`thm1560BackwardCutoffMass_of_pStar` over the proved Gaussian bound, worldline `P*`
containment and moving transport step. -/
theorem thm1560BackwardCutoffMass_sweep {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ : ℕ} :
    Thm1560BackwardCutoffMassStatement.{u} E n Δ :=
  thm1560BackwardCutoffMass_of_pStar thm1560LimitGaussianUpperPStar_closed thm1560WorldlinePStar
    thm1560CutoffTransportMoving_closed

/-- **The primed Nash core over the primed `𝒮*` cover**: `nashTransferCore'_of_children` with
the proved entropy convergence, pole mass and small-scale lower bound. -/
theorem nashTransferCore'_of_rowStarCover_sweep {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (hstar : NashRowStarCoverStatement'.{u} E) : NashTransferCoreStatement'.{u} E :=
  nashTransferCore'_of_children (nashTransferEntropyConvergence' E)
    (nashTransferSmallScale'_of_children (nashSmallScaleNullAe'_of_children nashRowPoleMass' hstar)
      (nashSmallScaleLowerBound'_proved E))

/-- **The 15.69 selfsimilar constant over the pole chart realization**, the primed Nash core and
CSR`(n, 3)`. -/
theorem thm1569SelfsimilarConstant_sweep {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hreal : Thm1569PoleTopChartRealizationStatement.{u} E)
    (hcore : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement'.{u} E)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3) :
    Thm1569SelfsimilarConstantStatement.{u} E :=
  thm1569SelfsimilarConstant_of_pole
    (thm1569PoleNashConvergence_of_singularNull E
      (thm1569PoleTopRadiusTransfer_of_nashTransferCore' E hcore) hreal
      (thm1569PoleTopSingularNull_of_csrThree hcsr))

/-- **Theorem 15.69 at `Δ = 4` in every dimension over the swept leaves.** -/
theorem thm1569_four_sweep
    (hcsr3 : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3)
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hreal : ∀ (n : ℕ) [NeZero n],
      Thm1569PoleTopChartRealizationStatement.{0} (EuclideanSpace ℝ (Fin n)))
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
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569'_of_leaves
    (thm1569SelfsimilarConstant_sweep (hreal n)
      (nashTransferCore'_of_rowStarCover_sweep (hstar n)) hcsr3)
    (hT n) (hS n) (hK n) (hP n) thm1528Cover_four (hcut n) (hmass n)
    (thm1569SurvivorTransport'_of_children (hMap n) (hPot n)
      (thm1569SurvivorMeasureTransport'_of_children (hMeas n) (hKer n) (hVol n)))
    (hEnd n) (nashTransferCore'_of_rowStarCover_sweep (hstar n))

/-- **Spine leaf C (`CentredForwardCoordinatesStatementGen` at `fiberFloorGen (n - 2)`) in every
dimension `n ≥ 2`**, from the proved `centredForwardCoordinatesGen` (J61). -/
theorem centredForwardCoordinatesGen_spineLeaf :
    ∀ n : ℕ, 2 ≤ n → CentredForwardCoordinatesStatementGen.{0}
      (EuclideanSpace ℝ (Fin n)) n (fiberFloorGen (n - 2)) :=
  fun n _ => centredForwardCoordinatesGen n _

/-! ## Box 2.16′ -/

/-- **ConeALE box #1′, `bamStruct_thm_2_16_Statement'`, after the J105 sweep.**
`bamStruct_thm_2_16'_of_openLeaves` with the spine leaf C proved, `h1560W` over `hstar` only
(cutoff mass proved), and `h1527` over its two Lemma 15.27 children. -/
theorem bamStruct_thm_2_16'_of_sweep
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hpole : ∀ (n : ℕ) [NeZero n], Lem1527RegularBeforeTopStatement.{0, 0} n)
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
    BamStructBoxes.bamStruct_thm_2_16_Statement' := by
  have hC := centredForwardCoordinatesGen_spineLeaf
  have hcsr : CanonicalSplittingRegularityFourStatement :=
    canonicalSplittingRegularityFour_of_spineLeaves hA hC hDevWA
  have hcsr3 := canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA
  have hRic : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    fun n => @thm1560RicciFlat_ofProvedGlue (EuclideanSpace ℝ (Fin n)) _ _ _
  have hK : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    fun n => @thm1560KernelIdentity (EuclideanSpace ℝ (Fin n)) _ _ _
  have h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4 := fun n _ =>
    (hcsr n).lem1527_eta_r_on_RR ⟨by norm_num, le_rfl⟩ (hvol n)
      (lem1527CutoffSmoothing_of_regularBeforeTop (hpole n))
  have h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
    thm1560Worldline_four_of_massStar (fun _ => thm1560BackwardCutoffMass_sweep) hstar
  have hBridgeStar : Box216BridgeStarStatement :=
    box216BridgeStar_of_children' hG hM hR @box216BridgeTransport 4 (by norm_num) hcsr
  have h229a' : Box216Claim229aStatement' :=
    box216Claim229a'_of_nullAt box210RowNash box210IntrinsicConvergence
      (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree hcsr3)
      (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
      box216RegSliceVolumeTransfer
  have hLen : Box216LengthSpaceStatement := @box216LengthSpaceStatement_holds
  exact @bamStruct_thm_2_16'_of_children_rowBridge hEnergy hFinBridge hRic hK h1527 h1560W h1560S
    h1560X hcsr hBridgeStar hFinStar h222' h229a' h229b h229d hMink hRem hExt hLen h246

/-! ## Boxes 2.18 and 2.18(e) -/

/-- **ConeALE box #5, `bamStruct_thm_2_18`, after the J105 sweep.**
`bamStruct_thm_2_18_of_children` with the J37 discharges, the spine over leaves A and hDevWA,
15.69 over `thm1569_four_sweep`, and `hcone`, `horb` over their children. -/
theorem bamStruct_thm_2_18_of_sweep
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hreal : ∀ (n : ℕ) [NeZero n],
      Thm1569PoleTopChartRealizationStatement.{0} (EuclideanSpace ℝ (Fin n)))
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
  bamStruct_thm_2_18_of_children (fun n _ => noncollapsedRFLimitRowBridge n)
    (thm1569_four_sweep
      (canonicalSplittingRegularityThree_of_spineLeaves hA
        centredForwardCoordinatesGen_spineLeaf hDevWA)
      hstar hreal hT hS hK hP hcut hmass hMap hPot hMeas hKer hVol hEnd)
    (canonicalSplittingRegularityFour_of_spineLeaves hA
      centredForwardCoordinatesGen_spineLeaf hDevWA)
    (fun _ _ => rowBridgeNashTransport) (fun _ _ => rowBridgeSolitonTransport) hfin
    (bamStruct_thm_2_4b_of_spineLeaves hA centredForwardCoordinatesGen_spineLeaf hDevWA)
    hstruct hmink htan
    (box218ConeOrPositive_of_children hnonneg hrigid) (box218Orbifold_of_children hchart hflat)

/-- **ConeALE box #7, `bamStruct_thm_2_18e`, after the J105 sweep.** As
`bamStruct_thm_2_18_of_sweep`; the tangent-flow child is over TFExists, TFStaticCone,
TFSliceIso and the TF scalar-zero children C2–C4 (C1 and Theorem 2.5 discharged). -/
theorem bamStruct_thm_2_18e_of_sweep
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hreal : ∀ (n : ℕ) [NeZero n],
      Thm1569PoleTopChartRealizationStatement.{0} (EuclideanSpace ℝ (Fin n)))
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
  bamStruct_thm_2_18e_of_children (fun n _ => noncollapsedRFLimitRowBridge n)
    (thm1569_four_sweep
      (canonicalSplittingRegularityThree_of_spineLeaves hA
        centredForwardCoordinatesGen_spineLeaf hDevWA)
      hstar hreal hT hS hK hP hcut hmass hMap hPot hMeas hKer hVol hEnd)
    (canonicalSplittingRegularityFour_of_spineLeaves hA
      centredForwardCoordinatesGen_spineLeaf hDevWA)
    (fun _ _ => rowBridgeNashTransport) (fun _ _ => rowBridgeSolitonTransport) hfin
    (bamStruct_thm_2_4b_of_spineLeaves hA centredForwardCoordinatesGen_spineLeaf hDevWA)
    hstruct hmink htan
    (box218ConeOrPositive_of_children hnonneg hrigid) (box218Orbifold_of_children hchart hflat)
    (box218TangentFlow_of_children hex
      (box218TFRicciFlat_of_scalarZero
        (box218TFScalarZero_of_children
          (bamStruct_thm_2_5_of_spineLeaves hA centredForwardCoordinatesGen_spineLeaf hDevWA)
          tfFDistZeroScalarFlatTransfer hD hF hSt))
      hTFcone hiso)

end RicciFlow.Bamler.Structure
