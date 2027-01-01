/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpineOverThreeLeaves
import RicciFlow.Bamler.Structure.CentredForwardHeatDefectGenProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineRebind
import RicciFlow.Bamler.Structure.Thm1560RowBallChartTransferProof
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1560WorldlinePStarProof
import RicciFlow.Bamler.Structure.Thm1569RowNashAnchorProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopRegularStarProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopSingularNullProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopChartRealizationProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorTransportPrimeProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorMeasureTransportSplit
import RicciFlow.Bamler.Structure.Thm1569CutoffFlowLineChainRuleProof
import RicciFlow.Bamler.Structure.Thm1569FlowC1LocalProof
import RicciFlow.Bamler.Structure.Thm1569FlowBoxChartProof
import RicciFlow.Bamler.Structure.RiemannianVolumeLocallyExpandingProof
import RicciFlow.Bamler.Structure.RiemannianVolumeDimZeroProof
import RicciFlow.Bamler.Structure.Lem222ScalarNonnegProof
import RicciFlow.Bamler.Structure.LimitChartPathNeighbourhoodProof
import RicciFlow.Bamler.Structure.NoncollapsedSpacetimeStarCoverFiniteSplit
import RicciFlow.Bamler.Structure.Box218ChildrenProof
import RicciFlow.Bamler.Structure.Box218TangentFlowProof
import RicciFlow.Bamler.Structure.Box218TFRicciFlatProof
import RicciFlow.Bamler.Structure.TFScalarZeroSplit
import RicciFlow.Bamler.Structure.TFFDistZeroScalarFlatTransferProof
import RicciFlow.Bamler.Structure.BoxesTwoSixteenEighteenRebind
import RicciFlow.Bamler.Structure.Lem1527RegularStarProof
import RicciFlow.Bamler.Structure.Lem1527RegularBeforeTopAdapter
import RicciFlow.Bamler.Structure.Lem1527CutoffSmoothingWrapper
import RicciFlow.Bamler.Structure.LimitRegularSmallParabolicBallProof

/-! # ConeALE Bamler III inputs: sweep J298 (2026-12-09)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Closers for the nine Bamler III ConeALE
inputs (`the project notes`) over their current open frontier, with the proofs of
the night substituted: `nashTransferCore'` (J292), `lem222ScalarNonneg` and
`thm1569PotentialGradientSqBound'` (J267, inside
`thm1569BackwardCutoffMass'_of_chainRule_sectionVolume`), `thm1569CutoffFlowLineChainRule`
(J268), `thm1569FlowLinePotentialConst'` (J256), `thm1569FlowBoxForwardFlowC1'` (J291),
`thm1569FlowBoxChart'` (J263), `riemannianVolumeLeImageOfLocallyExpanding` (J295),
`rowBridgeStarTransport` (J255, inside `box218Mink_of_csr_finiteChildren`), the shared window
bridge `boxFiniteWindowShared` (J234) and `centredForwardCoordinatesGen` (J61).

## Guard

* `NashTransferCoreStatement'` is always `nashTransferCore'` (J48 children), never derived from
  `hstar`. `lem1527RegularStar_coneALE` is the sibling of `lem1527RegularStar_of_starCover`
  with the core replaced, so the pole child of Lemma 15.27 is UNCONDITIONAL.
* Boxes 2.18 and 2.18(e) no longer bind `hstar` (it entered only through the core).
* `hstar` (box 2.16′ only, for Claim 15.65 `h1560W`) comes from B1-iii through
  `nashRowStarCover'_euclidean_of_spine_B1iii` (no B, B1, B1-ii, `Lem_tdrrm` (g)).
* No direct import of `BoxesTwoSixteenEighteenSweep`, `NashRowStarCoverGlue` or a
  `Box*Closure` module; no declaration of the first two is used (the needed sweep helpers have
  siblings here). The hypothesis-parametric frozen child closers
  `bamStruct_thm_2_18_of_children` and `bamStruct_thm_2_18e_of_children` (`Box*Closure` files)
  are used, as by every earlier box closer.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u uE

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-! ## Generic inputs -/

section Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (E1-b) and (E2) only.**
CT-2/3 from CT-F (`thm1569FlowLinePotentialConst'`), (a) (`thm1569FlowBoxChart'`) and the
(b-ii) volume over (E1-a) (`thm1569FlowBoxForwardFlowC1'`), (E1-b), (E2) and (b-ii-3)
(`riemannianVolumeLeImageOfLocallyExpanding`); then
`thm1569BackwardCutoffMass'_of_chainRule_sectionVolume` with the proved chain rule. -/
theorem thm1569BackwardCutoffMass'_coneALE {n Δ : ℕ}
    (hMetricLe : Thm1569FlowBoxForwardMetricLeStatement'.{u} E n Δ)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_chainRule_sectionVolume thm1569CutoffFlowLineChainRule
    (thm1569CutoffSectionVolume'_of_flowBoxVolume (thm1569FlowLinePotentialConst' (E := E))
      (thm1569FlowBoxChart' (E := E))
      (thm1569FlowBoxVolume'_of_flowChildren (thm1569FlowBoxForwardFlowC1' (E := E)) hMetricLe
        hE2 riemannianVolumeLeImageOfLocallyExpanding))

/-- **The 15.69 selfsimilar constant over CSR`(n, 3)` alone**: the pole chart realization and
the primed Nash core (`nashTransferCore'`) are proved. -/
theorem thm1569SelfsimilarConstant_coneALE
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3) :
    Thm1569SelfsimilarConstantStatement.{u} E :=
  thm1569SelfsimilarConstant_of_pole
    (thm1569PoleNashConvergence_of_singularNull E
      (thm1569PoleTopRadiusTransfer_of_nashTransferCore' E nashTransferCore')
      (thm1569PoleTopChartRealization E) (thm1569PoleTopSingularNull_of_csrThree hcsr))

end Generic

/-! ## Spine boxes 2.4(b), 2.5, Addendum 2.7, 2.10, 2.11 -/

/-- **Spine leaf C in every dimension `n ≥ 2`** (`centredForwardCoordinatesGen`, J61). -/
theorem centredForwardCoordinatesGen_coneALE :
    ∀ n : ℕ, 2 ≤ n → CentredForwardCoordinatesStatementGen.{0}
      (EuclideanSpace ℝ (Fin n)) n (fiberFloorGen (n - 2)) :=
  fun n _ => centredForwardCoordinatesGen n _

/-- **ConeALE input #4, Addendum 2.7, over spine leaves A and `hDevWA`.** -/
theorem bamStruct_add_2_7_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA

/-- **ConeALE input #5, Theorem 2.10, over spine leaves A and `hDevWA`.** -/
theorem bamStruct_thm_2_10_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA

/-- **ConeALE input #6, Theorem 2.11, over spine leaves A and `hDevWA`.** -/
theorem bamStruct_thm_2_11_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA

/-- **ConeALE input #3, Theorem 2.5, over spine leaves A and `hDevWA`.** -/
theorem bamStruct_thm_2_5_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA

/-- **ConeALE input #2, Theorem 2.4(b), over spine leaves A and `hDevWA`.** -/
theorem bamStruct_thm_2_4b_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA

/-! ## Theorem 15.69 at `Δ = 4` without `hstar` -/

/-- **Theorem 15.69 at `Δ = 4` in every dimension** over CSR`(n, 3)` and its remaining primed
leaves; the selfsimilar constant, the Theorem 15.28(a) cover, `hmass′` (over (E1-b), (E2)) and
the Nash core are discharged. -/
theorem thm1569_four_coneALE
    (hcsr3 : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 3)
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMetricLe : ∀ (n : ℕ) [NeZero n],
      Thm1569FlowBoxForwardMetricLeStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{0})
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
  fun n _ => thm1569'_of_leaves (thm1569SelfsimilarConstant_coneALE hcsr3)
    (hT n) (hS n) (hK n) (hP n) thm1528Cover_four (hcut n)
    (thm1569BackwardCutoffMass'_coneALE (hMetricLe n) hE2)
    (thm1569SurvivorTransport'_of_children (hMap n) (hPot n)
      (thm1569SurvivorMeasureTransport'_of_children (hMeas n) (hKer n) (hVol n)))
    (hEnd n) nashTransferCore'

/-! ## Boxes 2.18 and 2.18(e) -/

/-- **ConeALE input #9, `bamStruct_thm_2_18`, without `hstar`.** Sibling of
`bamStruct_thm_2_18_of_sweep`: spine over A and `hDevWA`, 15.69 by `thm1569_four_coneALE`,
`hfin` over the window residue and (R1), (R2) (`box218SolitonFinite_of_shared_parabolic`, shared
window bridge proved), `hmink` over (W), (TW), (R1), (RT), (i-b), (ii)
(`box218Mink_of_csr_finiteChildren`), `hcone` and `horb` over their children. -/
theorem bamStruct_thm_2_18_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMetricLe : ∀ (n : ℕ) [NeZero n],
      Thm1569FlowBoxForwardMetricLeStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{0})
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
    (h218W : Box218SolitonWindowStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hTW : RowBridgeStarTransportOnStatement)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hstruct : Box218RegularStructureStatement) (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement) :
    BamStructBoxes.bamStruct_thm_2_18_Statement :=
  have hcsr := canonicalSplittingRegularityFour_of_spineLeaves hA
    centredForwardCoordinatesGen_coneALE hDevWA
  bamStruct_thm_2_18_of_children (fun n _ => noncollapsedRFLimitRowBridge n)
    (thm1569_four_coneALE
      (canonicalSplittingRegularityThree_of_spineLeaves hA centredForwardCoordinatesGen_coneALE
        hDevWA) hT hS hK hP hcut hMetricLe hE2 hMap hPot hMeas hKer hVol hEnd)
    hcsr (fun _ _ => rowBridgeNashTransport) (fun _ _ => rowBridgeSolitonTransport)
    (box218SolitonFinite_of_shared_parabolic (fun n _ => boxFiniteWindowShared n) h218W
      (fun n _ => noncollapsedRFLimitParabolicRescale_of_children (hR1 n) (hR2 n)))
    (bamStruct_thm_2_4b_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA)
    hstruct (box218Mink_of_csr_finiteChildren hcsr hW hTW hR1 hRT hib hdiam) htan
    (box218ConeOrPositive_of_children hnonneg hrigid) (box218Orbifold_of_children hchart hflat)

/-- **ConeALE input #10, `bamStruct_thm_2_18e`, without `hstar`.** As
`bamStruct_thm_2_18_coneALE`; the tangent-flow child over TFExists, TFStaticCone, TFSliceIso and
the TF scalar-zero children C2–C4 (C1 `tfFDistZeroScalarFlatTransfer`, Theorem 2.5 from the
spine). -/
theorem bamStruct_thm_2_18e_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hMetricLe : ∀ (n : ℕ) [NeZero n],
      Thm1569FlowBoxForwardMetricLeStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hE2 : RiemannianEDistLocallyNonexpandingOfMetricLeStatement.{0})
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
    (h218W : Box218SolitonWindowStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n)
    (hR2 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleTransportStatement n)
    (hW : LimitRowSlabLimitOnStarCoverStatement) (hTW : RowBridgeStarTransportOnStatement)
    (hRT : NoncollapsedSpacetimeStarCoverRescaleTransportStatement)
    (hib : SingularSliceTimeTransportStatement) (hdiam : SingularSlicePStarDiamStatement)
    (hstruct : Box218RegularStructureStatement) (htan : Box218TangentConeStatement)
    (hnonneg : Box218ScalarNonnegStatement) (hrigid : Box218ConeOfScalarZeroStatement)
    (hchart : Box218OrbifoldChartStatement) (hflat : Box218FlatOfScalarZeroStatement)
    (hex : Box218TFExistsStatement) (hTFcone : Box218TFStaticConeStatement)
    (hiso : Box218TFSliceIsoStatement) (hD : TFDiagonalRowsScalarL1Statement)
    (hF : RowScalarL1ScalarFlatStatement) (hSt : Box218ScalarTightStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  have hcsr := canonicalSplittingRegularityFour_of_spineLeaves hA
    centredForwardCoordinatesGen_coneALE hDevWA
  bamStruct_thm_2_18e_of_children (fun n _ => noncollapsedRFLimitRowBridge n)
    (thm1569_four_coneALE
      (canonicalSplittingRegularityThree_of_spineLeaves hA centredForwardCoordinatesGen_coneALE
        hDevWA) hT hS hK hP hcut hMetricLe hE2 hMap hPot hMeas hKer hVol hEnd)
    hcsr (fun _ _ => rowBridgeNashTransport) (fun _ _ => rowBridgeSolitonTransport)
    (box218SolitonFinite_of_shared_parabolic (fun n _ => boxFiniteWindowShared n) h218W
      (fun n _ => noncollapsedRFLimitParabolicRescale_of_children (hR1 n) (hR2 n)))
    (bamStruct_thm_2_4b_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA)
    hstruct (box218Mink_of_csr_finiteChildren hcsr hW hTW hR1 hRT hib hdiam) htan
    (box218ConeOrPositive_of_children hnonneg hrigid) (box218Orbifold_of_children hchart hflat)
    (box218TangentFlow_of_children hex
      (box218TFRicciFlat_of_scalarZero
        (box218TFScalarZero_of_children
          (bamStruct_thm_2_5_of_spineLeaves hA centredForwardCoordinatesGen_coneALE hDevWA)
          tfFDistZeroScalarFlatTransfer hD hF hSt))
      hTFcone hiso)

/-! ## Box 2.16′ -/

/-- **`ℛ ⊆ ℛ*` below the top time for the pole of Lemma 15.27, UNCONDITIONAL**
(`Cor_RRstar_RR`, l.5264). Sibling of `lem1527RegularStar_of_starCover` (J141) with the core
`nashTransferCore'` (J48 children) in place of the `hstar`-derived one; proof otherwise
verbatim. -/
theorem lem1527RegularStar_coneALE {n : ℕ} [NeZero n] :
    Lem1527RegularStarStatement.{u, u} n := by
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK
    T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hconv ρ hρ
    Pinf Cρ domainsρ Pρ C1 hC1 hC1t hconv1 hI hIn hcompat x hx hxT
  have hfullP : Pinf.IsFullyDefinedOn Iinf :=
    MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl
  have heq : Pinf.times = Iinf := Pinf.subset.antisymm hfullP
  have hIinf : Iinf.OrdConnected := heq ▸ hiInf
  have hleftI : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t := heq ▸ hleftInf
  have hTI : IsGreatest Iinf T := heq ▸ hTInf
  obtain ⟨_tm, _hsub, hS, hiff⟩ := original_terminal_support_setting
    (D := fun k => (D (ρ k)).carrier) (g := fun k => (S (ρ k)).base.metric)
    (K := fun k => K (ρ k)) (fun k => hi (ρ k)) (fun k => hleft (ρ k)) (fun k => hf (ρ k))
    (fun k => hK (ρ k)) (fun k => hT (ρ k)) (fun k => p (ρ k)) Pinf hfullP hIinf hleftI hHInf
    hTI hpoint C1 hconv1
  set C' := C1.insertPoint T subset_rfl hTI.1 _tm _hsub with hC'
  have hS' : Setting Pρ C' {T} (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) := by
    rw [finrank_euclideanSpace_fin]
    exact hS
  obtain ⟨τ₁, Y₁, hτ₁, -, hunif⟩ := lem1527UniformNoncollapsing
    (D := fun k => (D k).carrier) (g := fun k => (S k).base.metric) hi hleft hf hK hT hτ₀ p
    hanchor hN
  let row : ∀ k, NashSupportRow'.{u} (EuclideanSpace ℝ (Fin n)) τ₁ Y₁ (Pρ (some k)) :=
    fun k =>
    { M := M (ρ k)
      D := (D (ρ k)).carrier
      ordConnected := hi (ρ k)
      metric := (S (ρ k)).base.metric
      isRicciFlowOn := hf (ρ k)
      kernel := K (ρ k)
      isKernel := hK (ρ k)
      top := T
      isGreatest := hT (ρ k)
      pole := p (ρ k)
      ambient_subset := subset_rfl
      noncollapsed_mem := (hunif (ρ k)).1
      noncollapsed := (hunif (ρ k)).2
      point := fun z => z.point.val
      realize := ⟨(MetricFlowPair.restrict_self_of_times_eq _ rfl).symm, fun z z' h => by
        have hz := NashSupportRow'.point_spec_self (sources (ρ k)) rfl z z' h
        subst hz
        rfl⟩ }
  have hsm := mem_smoothSet_of_nashTransferCore' nashTransferCore'
    Pρ C' {T} hS' hIn hτ₁ row ⟨T, fun _ => le_rfl⟩ x hx ⟨T, hTI.1, hxT⟩
  obtain ⟨w⟩ := hsm
  exact ⟨{ w with converges := (hiff _ _ (hTInf.2 x.time.2)).mp w.converges }⟩

/-- **Lemma 15.27 at `Δ = 4` in every dimension over CSR`(n, 4)` and `hvol` only**: the pole
child is `lem1527RegularStar_coneALE`. -/
theorem lem1527_four_coneALE
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n) :
    ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4 := fun n _ =>
  (hcsr n).lem1527_eta_r_on_RR ⟨by norm_num, le_rfl⟩ (hvol n)
    (lem1527CutoffSmoothing_of_regularBeforeTop
      (lem1527RegularBeforeTop_of_chartDim
        (lem1527RegularChartDim_of_regularStar lem1527RegularStar_coneALE)))

/-- **ConeALE input #7′, `bamStruct_thm_2_16_Statement'`.** Sibling of
`bamStruct_thm_2_16'_of_sweep'''` without the sweep file: `h1527` by `lem1527_four_coneALE`,
`h1560W` over the proved cutoff mass and `hstar` from B1-iii
(`nashRowStarCover'_euclidean_of_spine_B1iii`), `hFinBridge` proved, `hFinStar` over the window
residue and (R1), (R2), `hMink` over (W), (TW), (R1), (RT), (i-b), (ii). -/
theorem bamStruct_thm_2_16'_coneALE
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hiii : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLimitCurvatureRadiusFloorStatement'.{0} (EuclideanSpace ℝ (Fin n)))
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
    BamStructBoxes.bamStruct_thm_2_16_Statement' := by
  have hC := centredForwardCoordinatesGen_coneALE
  have hcsr : CanonicalSplittingRegularityFourStatement :=
    canonicalSplittingRegularityFour_of_spineLeaves hA hC hDevWA
  have hcsr3 := canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA
  have hstar := nashRowStarCover'_euclidean_of_spine_B1iii hA hDevWA hiii
  have hRic : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    fun n => @thm1560RicciFlat_ofProvedGlue (EuclideanSpace ℝ (Fin n)) _ _ _
  have hK : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    fun n => @thm1560KernelIdentity (EuclideanSpace ℝ (Fin n)) _ _ _
  have h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
    thm1560Worldline_four_of_massStar
      (fun _ => thm1560BackwardCutoffMass_of_pStar thm1560LimitGaussianUpperPStar_closed
        thm1560WorldlinePStar thm1560CutoffTransportMoving_closed) hstar
  have hBridgeStar : Box216BridgeStarStatement :=
    box216BridgeStar_of_children' hG hM hR @box216BridgeTransport 4 (by norm_num) hcsr
  have h229a' : Box216Claim229aStatement' :=
    box216Claim229a'_of_nullAt box210RowNash box210IntrinsicConvergence
      (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree hcsr3)
      (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
      box216RegSliceVolumeTransfer
  have hLen : Box216LengthSpaceStatement := @box216LengthSpaceStatement_holds
  have hFinStar : Box216FiniteStarStatement :=
    box216FiniteStar_of_shared_parabolic (fun n _ => boxFiniteWindowShared n) h216W
      (fun n _ => noncollapsedRFLimitParabolicRescale_of_children (hR1 n) (hR2 n))
  exact @bamStruct_thm_2_16'_of_children_rowBridge hEnergy
    (fun n _ => noncollapsedRFLimitRowBridgeFinite n) hRic hK (lem1527_four_coneALE hcsr hvol)
    h1560W h1560S h1560X hcsr hBridgeStar hFinStar h222' h229a' h229b h229d
    (box216Mink_of_csr_finiteChildren hcsr hW hTW hR1 hRT hib hdiam) hRem hExt hLen h246

end RicciFlow.Bamler.Structure
