/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216ClosurePrimeRowBridge
import RicciFlow.Bamler.Structure.Box216BridgeTransport
import RicciFlow.Bamler.Structure.Box216Claim229aNullAt
import RicciFlow.Bamler.Structure.Box216RegSliceVolumeTransfer
import RicciFlow.Bamler.Structure.Box216LengthSpace
import RicciFlow.Bamler.Structure.Box218eClosure
import RicciFlow.Bamler.Structure.Box210Closed
import RicciFlow.Bamler.Structure.NashSupportRowIdentityBox210
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowMass
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowNash
import RicciFlow.Bamler.Structure.RowBridgeNashTransport
import RicciFlow.Bamler.Structure.RowBridgeSolitonTransport
import RicciFlow.Bamler.Structure.Thm1560RicciFlatAssembly
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWARebind
import RicciFlow.Bamler.Structure.Thm1569PrimeNoAntecedents
import RicciFlow.Bamler.Structure.Thm1528CoverViaPole
import RicciFlow.Bamler.Structure.LimitRowWindowRadiusTransferProof
import RicciFlow.Bamler.Structure.BoxesOverHLimGenLeaves
import RicciFlow.Bamler.Structure.SpineCSRFourOverHLimGen

/-! # ConeALE boxes 2.16′, 2.18 and 2.18(e) over their open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16 (l.711–735, proof
l.7535–7648) and Theorem 2.18 (l.746–772, proof l.7650–7664). Assembly glue only; no new
mathematics and no new statements.

The closers `bamStruct_thm_2_16'_of_children_rowBridge`, `bamStruct_thm_2_18_of_children` and
`bamStruct_thm_2_18e_of_children` are rebound with every binder that is now proved discharged:

* `hcsr` (Assumption 15.6 at `Δ = 4`, every `n`) from hLim-Gen in every dimension `n ≥ 2`
  (`canonicalSplittingRegularityFour_of_hLimGen`), hence from the three general-`n` leaves of
  `centredSplitStaticEntropyLimitGen_of_stageChildren`: `CentredSplitStaticLimitStatementGen`,
  `CentredBlowDownChartsStatementGen`, `WeakBckwdsFlatDevelopmentWAStatement` (over `ℝⁿ`,
  `n ≥ 2`, universe `0`). Box #8 (`h24b`, Theorem 2.4(b)) over the same three leaves
  (`bamStruct_thm_2_4b_of_hLimGenLeaves`).
* 2.16′: `h1560Ric` (`thm1560RicciFlat_of_glue_star` over the proved gluing and `ℛ ⊆ ℛ*`),
  `h1560K` (`thm1560KernelIdentity`), `hLen` (`box216LengthSpaceStatement_holds`), the
  transport child of `hBridgeStar` (`box216BridgeTransport`, so `hBridgeStar` is replaced by the
  other three children of `box216BridgeStar'_of_children`), and Claim 22.9(a)′ (`h229a'`,
  `box216Claim229a'_of_nullAt` over the proved `box210RowNash`, `box210IntrinsicConvergence`,
  pole mass and volume transfer, with the uniform cover from Assumption 15.6 at `Δ = 3`, i.e.
  from the same three leaves).
* 2.18 and 2.18(e): `hbridge` (`noncollapsedRFLimitRowBridge`), `hN`
  (`rowBridgeNashTransport`), `hSol` (`rowBridgeSolitonTransport`), and `h1569` through the
  primed `thm1569'_of_leaves` (no `NashTransferCoreStatement` / `Lem1527Statement` antecedents).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

/-! ## Proved inputs -/

/-- **Theorem 15.60 (1), `Ric = 0` on the window limit, with no hypotheses**: the proved gluing
along the row (`limitRowSpacetimeGlueAlong`) and `ℛ ⊆ ℛ*` (`limitRowRegularStar`) in
`thm1560RicciFlat_of_glue_star`. -/
theorem thm1560RicciFlat_ofProvedGlue {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_glue_star (limitRowSpacetimeGlueAlong (E := E)) (limitRowRegularStar E)

/-- **The box hypothesis `hcsr` (Assumption 15.6 at `Δ = 4`, every `n`) over the three hLim-Gen
leaves**: `canonicalSplittingRegularityFour_of_hLimGen` with hLim-Gen at each `n ≥ 2` from
`centredSplitStaticEntropyLimitGen_of_stageChildren`. -/
theorem canonicalSplittingRegularityFour_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    CanonicalSplittingRegularityFourStatement :=
  canonicalSplittingRegularityFour_of_hLimGen fun n hn =>
    centredSplitStaticEntropyLimitGen_of_stageChildren (hLimit n hn) (hCharts n hn) (hDevWA n hn)

/-- **Claim 22.9(a) in the (22.5′) form over the three hLim-Gen leaves.**
`box216Claim229a'_of_nullAt` with the proved row Nash bound, intrinsic convergence, pole mass
and regular-slice volume transfer, and the uniform subsequence cover from Assumption 15.6 at
`Δ = 3` in every dimension (`csrThree_all_of_hLimGenLeaves`). -/
theorem box216Claim229a'_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    Box216Claim229aStatement' :=
  box216Claim229a'_of_nullAt box210RowNash box210IntrinsicConvergence
    (noncollapsedRFLimitSubseqStarCoverUnif_of_csrThree
      (csrThree_all_of_hLimGenLeaves hLimit hCharts hDevWA))
    (noncollapsedRFLimitPoleMass_of_nash noncollapsedRFLimitRowNash)
    box216RegSliceVolumeTransfer

/-! ## Box 2.16′ -/

/-- **ConeALE box #1′, `bamStruct_thm_2_16_Statement'`, over its open leaves.**
`bamStruct_thm_2_16'_of_children_rowBridge` with `h1560Ric`, `h1560K`, `hLen` and `h229a'`
proved, `hcsr` from the three hLim-Gen leaves, and `hBridgeStar` from the three open children of
`box216BridgeStar'_of_children` with the proved transport child, at `Δ = 4`. -/
theorem bamStruct_thm_2_16'_of_openLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4)
    (h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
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
  have hcsr : CanonicalSplittingRegularityFourStatement :=
    canonicalSplittingRegularityFour_of_hLimGenLeaves hLimit hCharts hDevWA
  have hRic : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    fun n => @thm1560RicciFlat_ofProvedGlue (EuclideanSpace ℝ (Fin n)) _ _ _
  have hK : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    fun n => @thm1560KernelIdentity (EuclideanSpace ℝ (Fin n)) _ _ _
  have hBridgeStar : Box216BridgeStarStatement :=
    box216BridgeStar_of_children' hG hM hR @box216BridgeTransport 4 (by norm_num) hcsr
  have h229a' : Box216Claim229aStatement' :=
    box216Claim229a'_of_hLimGenLeaves hLimit hCharts hDevWA
  have hLen : Box216LengthSpaceStatement := @box216LengthSpaceStatement_holds
  exact @bamStruct_thm_2_16'_of_children_rowBridge hEnergy hFinBridge hRic hK h1527 h1560W h1560S
    h1560X hcsr hBridgeStar hFinStar h222' h229a' h229b h229d hMink hRem hExt hLen h246

/-! ## Boxes 2.18 and 2.18(e) -/

/-- **Theorem 15.28(a) at `Δ = 4` in every dimension, through the pole-truncated
Proposition 15.26** (`thm1528Cover_of_pole`, J25) with the proved radius transfer
`limitRowWindowRadiusTransfer` (J44). For `n ≥ 2` the large-`Δ` child is
`thm1528StarEmptyLargeDelta_of_le` (`4 ≤ n + 2`); at `n = 1` it is the binder `hbig1`. -/
theorem thm1528Cover_four_of_dimOne
    (hbig1 : Thm1528StarEmptyLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4) :
    ∀ (n : ℕ) [NeZero n], Thm1528CoverStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 := by
  intro n _
  have hbig : Thm1528StarEmptyLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4 := by
    by_cases h : 4 ≤ n + 2
    · exact thm1528StarEmptyLargeDelta_of_le (E := EuclideanSpace ℝ (Fin n)) h
    · obtain rfl : n = 1 := by have := NeZero.ne n; omega
      exact hbig1
  have htr : LimitRowWindowRadiusTransferStatement.{0} (EuclideanSpace ℝ (Fin n)) :=
    @limitRowWindowRadiusTransfer (EuclideanSpace ℝ (Fin n)) _ _ _
  exact @thm1528Cover_of_pole (EuclideanSpace ℝ (Fin n)) _ _ _ n 4 hbig htr

/-- **Theorem 15.69 at `Δ = 4` in every dimension over its primed leaves**
(`thm1569'_of_leaves`), in the binder shape of the 2.18 closers. -/
theorem thm1569_four_of_primeLeaves
    (hA : ∀ (n : ℕ) [NeZero n],
      Thm1569SelfsimilarConstantStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hbig1 : Thm1528StarEmptyLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hTr : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hN' : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashTransferCoreStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun n _ => thm1569'_of_leaves (hA n) (hT n) (hS n) (hK n) (hP n)
    (thm1528Cover_four_of_dimOne hbig1 n) (hcut n) (hmass n) (hTr n) (hEnd n)
    (hN' n)

/-- **ConeALE box #5, `bamStruct_thm_2_18`, over its open leaves.**
`bamStruct_thm_2_18_of_children` with `hbridge`, `hN`, `hSol` proved, `hcsr` and `h24b` from
the three hLim-Gen leaves, and `h1569` over the primed 15.69 leaves. -/
theorem bamStruct_thm_2_18_of_openLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hA : ∀ (n : ℕ) [NeZero n],
      Thm1569SelfsimilarConstantStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hbig1 : Thm1528StarEmptyLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hTr : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hN' : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashTransferCoreStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement) (hcone : Box218ConeOrPositiveStatement)
    (horb : Box218OrbifoldStatement) : BamStructBoxes.bamStruct_thm_2_18_Statement :=
  bamStruct_thm_2_18_of_children (fun n _ => noncollapsedRFLimitRowBridge n)
    (thm1569_four_of_primeLeaves hA hT hS hK hP hbig1 hcut hmass hTr hEnd hN')
    (canonicalSplittingRegularityFour_of_hLimGenLeaves hLimit hCharts hDevWA)
    (fun _ _ => rowBridgeNashTransport) (fun _ _ => rowBridgeSolitonTransport) hfin
    (bamStruct_thm_2_4b_of_hLimGenLeaves hLimit hCharts hDevWA) hstruct hmink htan hcone horb

/-- **ConeALE box #7, `bamStruct_thm_2_18e`, over its open leaves.**
`bamStruct_thm_2_18e_of_children` with the same discharges as
`bamStruct_thm_2_18_of_openLeaves`; the extra child is `Box218TangentFlowStatement`. -/
theorem bamStruct_thm_2_18e_of_openLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hA : ∀ (n : ℕ) [NeZero n],
      Thm1569SelfsimilarConstantStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ (n : ℕ) [NeZero n], Thm1569ScalarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hbig1 : Thm1528StarEmptyLargeDeltaStatement.{0} (EuclideanSpace ℝ (Fin 1)) 1 4)
    (hcut : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hmass : ∀ (n : ℕ) [NeZero n],
      Thm1569BackwardCutoffMassStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hTr : ∀ (n : ℕ) [NeZero n],
      Thm1569SurvivorTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hEnd : ∀ (n : ℕ) [NeZero n],
      Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hN' : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashTransferCoreStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hfin : Box218SolitonFiniteStatement)
    (hstruct : Box218RegularStructureStatement) (hmink : Box218MinkowskiStatement)
    (htan : Box218TangentConeStatement) (hcone : Box218ConeOrPositiveStatement)
    (horb : Box218OrbifoldStatement) (htf : Box218TangentFlowStatement) :
    BamStructBoxes.bamStruct_thm_2_18e_Statement :=
  bamStruct_thm_2_18e_of_children (fun n _ => noncollapsedRFLimitRowBridge n)
    (thm1569_four_of_primeLeaves hA hT hS hK hP hbig1 hcut hmass hTr hEnd hN')
    (canonicalSplittingRegularityFour_of_hLimGenLeaves hLimit hCharts hDevWA)
    (fun _ _ => rowBridgeNashTransport) (fun _ _ => rowBridgeSolitonTransport) hfin
    (bamStruct_thm_2_4b_of_hLimGenLeaves hLimit hCharts hDevWA) hstruct hmink htan hcone horb htf

end RicciFlow.Bamler.Structure
