/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowStarCoverGlue
import RicciFlow.Bamler.Structure.Thm1569PotentialSublevelPStarProof

/-! # Box sweep 1 (J203): boxes 2.16′, 2.18 and 2.18(e) over the current frontier

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16 (l.711–735, proof
l.7535–7648) and Theorem 2.18 (l.746–772, proof l.7650–7664). Assembly glue only, no new
statements.

Sweep of every binder of `bamStruct_thm_2_16'_of_B1`, `bamStruct_thm_2_18_of_B1` and
`bamStruct_thm_2_18e_of_B1` (J198) other than the spine / B1 leaves `hA`, `hDevWA`, `hB1`,
against the committed `lean/RicciFlow` tree:

* `hmass` (`Thm1569BackwardCutoffMassStatement'` at `Δ = 4`): replaced by its children,
  `Thm1569CutoffTransportStatement'` (J134, `thm1569BackwardCutoffMass'_of_children`) and
  `Thm1569LimitGaussianUpperPStarAnyBaseStatement` (J191,
  `thm1569PotentialSublevelPStar_of_gaussian`, which discharges J134's second child
  `Thm1569PotentialSublevelPStarStatement`).
* Every other binder has no producer (proved theorem or `_of_*` closer) at HEAD, neither at
  general `n` nor at `n = 4`; they are carried unchanged.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **Theorem 15.69 cutoff mass (`hmass`), over the transport step and the any-base Gaussian
bound**: J134's closer with its potential-sublevel child discharged by J191. -/
theorem thm1569BackwardCutoffMass'_of_transportGaussian {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ : ℕ}
    (hCT : Thm1569CutoffTransportStatement'.{u} E n Δ)
    (hGauss : Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_children hCT (thm1569PotentialSublevelPStar_of_gaussian hGauss)

/-- **ConeALE box #1′ after box sweep 1.** Identical to `bamStruct_thm_2_16'_of_B1`: no binder
of box 2.16′ beyond the spine / B1 leaves has a producer at HEAD. -/
theorem bamStruct_thm_2_16'_of_sweepOne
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
  bamStruct_thm_2_16'_of_B1 hA hDevWA hB1 hvol hEnergy hFinBridge h1560S h1560X hG hM hR
    hFinStar h222' h229b h229d hMink hRem hExt h246

/-- **ConeALE box #5 after box sweep 1.** `bamStruct_thm_2_18_of_B1` with `hmass` replaced by
its children `hCT` (cutoff transport, J134) and `hGauss` (any-base Gaussian bound, J191). -/
theorem bamStruct_thm_2_18_of_sweepOne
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
    (hCT : ∀ (n : ℕ) [NeZero n],
      Thm1569CutoffTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hGauss : ∀ n : ℕ,
      Thm1569LimitGaussianUpperPStarAnyBaseStatement.{0} (EuclideanSpace ℝ (Fin n)))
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
  bamStruct_thm_2_18_of_B1 hA hDevWA hB1 hT hS hK hP hcut
    (fun n _ => thm1569BackwardCutoffMass'_of_transportGaussian (hCT n) (hGauss n))
    hMap hPot hMeas hKer hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat

/-- **ConeALE box #7 after box sweep 1.** `bamStruct_thm_2_18e_of_B1` with `hmass` replaced as
in `bamStruct_thm_2_18_of_sweepOne`. -/
theorem bamStruct_thm_2_18e_of_sweepOne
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
    (hCT : ∀ (n : ℕ) [NeZero n],
      Thm1569CutoffTransportStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hGauss : ∀ n : ℕ,
      Thm1569LimitGaussianUpperPStarAnyBaseStatement.{0} (EuclideanSpace ℝ (Fin n)))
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
  bamStruct_thm_2_18e_of_B1 hA hDevWA hB1 hT hS hK hP hcut
    (fun n _ => thm1569BackwardCutoffMass'_of_transportGaussian (hCT n) (hGauss n))
    hMap hPot hMeas hKer hVol hEnd hfin hstruct hmink htan hnonneg hrigid hchart hflat hex
    hTFcone hiso hD hF hSt

end RicciFlow.Bamler.Structure
