/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalContinuousRadius
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassChildren
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorStatement
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpoint
import RicciFlow.Bamler.Structure.Prop173ConeCompleteness
import RicciFlow.Bamler.Structure.Prop173ConeLink
import RicciFlow.Bamler.Structure.Prop173FactorTen
import RicciFlow.Bamler.Structure.Prop173Skeleton
import RicciFlow.Bamler.Structure.Prop173Statement
import RicciFlow.Bamler.Structure.Prop17ConeChartsReduction
import RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationGramPoint
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationOscillation
import RicciFlow.Bamler.Structure.SliceChartGramPointChildren
import RicciFlow.Bamler.Structure.SliceChartOscillationChart
import RicciFlow.Bamler.Structure.SliceChartOscillationDerivative
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfNormalizedRows
import RicciFlow.Bamler.Structure.ConeLimitEngineCone
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassChildren
import RicciFlow.Bamler.Structure.WorkingAssumption
import RicciFlow.VolumeDichotomy.BamlerUnitRegularity
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTailStatement
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularity
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorRows
import RicciFlow.Bamler.Structure.CodimTwoAlmostStatic
import RicciFlow.Bamler.Structure.CodimTwoStaticCone
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone
import RicciFlow.Bamler.Structure.ConeLimitCentred
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.Prop171Assembly
import RicciFlow.Bamler.Structure.Prop173EveryScale
import RicciFlow.Bamler.Structure.Prop173FactorTenImprovement
import RicciFlow.Bamler.Structure.SliceChartGramPointOscillationChildren
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivative
import RicciFlow.Bamler.Structure.SliceChartUniformChartChildren
import RicciFlow.Bamler.Structure.Prop173FactorTenEntropy
import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities
import RicciFlow.Bamler.Structure.ConeLimitHessianCone
import RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannianChildren
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalar
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegree
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGeneric
import RicciFlow.Bamler.Structure.CodimTwoGoodRegion
import RicciFlow.Bamler.Structure.WeakToStrongClosenessStatement
import RicciFlow.Bamler.Structure.ImproveCoordinateStatement
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderTwo
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderThree
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation

/-! # Bamler III skeleton SK1: frozen node statements

Coordinator-owned. Each `SK.<NodeId>` is an `abbrev` for the existing Lean statement
that the project notes (revision SK1)
names for that node, with the original universe and explicit arguments. Source:
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Workers never edit this file; a changed frozen
statement must break `RicciFlow.Bamler.Skeleton.Edges`.
-/

set_option autoImplicit false
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Skeleton

/-- Ledger `Aspt15.6` (label `Aspt_working_ass`, TeX line 4581). Pins
`RicciFlow.Bamler.Structure.CanonicalSplittingRegularity`. -/
abbrev SK.Aspt15_6.{u}
    (n Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CanonicalSplittingRegularity.{u} n Δ

/-- Ledger `Lem15.16` (label `Lem_tdrrm`, TeX line 4741). Pins
`RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSelection`. -/
abbrev SK.Lem15_16.{u, v} : Prop :=
  RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSelection.{u, v}

/-- Ledger `Thm15.80` (label `Thm_limit_from_almost_cone`, TeX line 5742). Pins
`RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsStatement`. -/
abbrev SK.Thm15_80_ConeLinkCharts.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsStatement.{u, uE} E

/-- Ledger `Thm15.80` (label `Thm_limit_from_almost_cone`, TeX line 5742). Pins
`RicciFlow.Bamler.Structure.UnitOneSplitStaticOrientedConeChartsProduction`. -/
abbrev SK.Thm15_80_ConeChartsProduction.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.UnitOneSplitStaticOrientedConeChartsProduction.{u, uE} E

/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984). Pins
`RicciFlow.Bamler.Structure.UnitOneSplitStaticRadiusBound`. -/
abbrev SK.Prop17_1.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : ℝ) : Prop :=
  RicciFlow.Bamler.Structure.UnitOneSplitStaticRadiusBound.{u, uE} E A

/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Pins
`RicciFlow.Bamler.Structure.Prop173Statement`. -/
abbrev SK.Prop17_3.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.Prop173Statement.{u, uE} E

/-- Ledger `Prop17.30` (label `Prop_Slicing`, TeX line 6425). Pins
`RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement`. -/
abbrev SK.Prop17_30.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement.{u, uE}

/-- Ledger `Lem17.34` (label `Lem_almost_eucl_slice_loc`, TeX line 6493). Pins
`RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement`. -/
abbrev SK.Lem17_34.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement.{u, uE}

/-- Ledger `Lem17.59` (label `Lem_curv_bound_slice`, TeX line 6981). Pins
`RicciFlow.Bamler.Structure.SelectedFiberFactorTenStatement`. -/
abbrev SK.Lem17_59.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.SelectedFiberFactorTenStatement.{u, uE} E

/-- Ledger `Lem17.64` (label `Lem_improve_rrm_10`, TeX line 7078). Pins
`RicciFlow.Bamler.Structure.FactorTenImprovementStatement`. -/
abbrev SK.Lem17_64.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.FactorTenImprovementStatement.{u, uE} E

/-- Ledger `T3.ConeChartsProduction` (label `UnitOneSplitStaticOrientedConeChartsProduction`, no
TeX line (T3 child)). Pins
`RicciFlow.Bamler.Structure.UnitOneSplitStaticOrientedConeChartsProduction`. -/
abbrev SK.T3_ConeChartsProduction.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.UnitOneSplitStaticOrientedConeChartsProduction.{u, uE} E

/-- Ledger `T3.Area` (label `ClosedRowAttainedAreaOfKernelMassStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassStatement`. -/
abbrev SK.T3_Area.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassStatement.{u, uE}

/-- Ledger `T3.SliceChart` (label `SelectedFiberSliceChartStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement`. -/
abbrev SK.T3_SliceChart.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement.{u, uE}

/-- Ledger `T3.GramPoint` (label `SliceChartGramPointStatement`, no TeX line (T3 child)). Pins
`RicciFlow.Bamler.Structure.SliceChartGramPointStatement`. -/
abbrev SK.T3_GramPoint.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartGramPointStatement.{u, uE}

/-- Ledger `T3.Oscillation` (label `SliceChartOscillationStatement`, no TeX line (T3 child)). Pins
`RicciFlow.Bamler.Structure.SliceChartOscillationStatement`. -/
abbrev SK.T3_Oscillation.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartOscillationStatement.{u, uE}

/-- Ledger `T3.InteriorDerivative` (label `SliceChartInteriorDerivativeStatement`, no TeX line (T3
child)). Pins `RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeStatement`. -/
abbrev SK.T3_InteriorDerivative.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeStatement.{u, uE}

/-- Ledger `T3.UniformChart` (label `SliceChartUniformChartStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.SliceChartUniformChartStatement`. -/
abbrev SK.T3_UniformChart.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartUniformChartStatement.{u, uE}

/-- Ledger `T3.FactorTenImprovement` (label `FactorTenImprovementStatement`, no TeX line (T3
child)). Pins `RicciFlow.Bamler.Structure.FactorTenImprovementStatement`. -/
abbrev SK.T3_FactorTenImprovement.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.FactorTenImprovementStatement.{u, uE} E

/-- Ledger `T3.ConeLinkCharts` (label `TwoSplitConeLinkChartsStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsStatement`. -/
abbrev SK.T3_ConeLinkCharts.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.TwoSplitConeLinkChartsStatement.{u, uE} E

/-- Ledger `T3.FloorChords` (label `TwoSplitConeFloorChordsStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.TwoSplitConeFloorChordsStatement`. -/
abbrev SK.T3_FloorChords.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.TwoSplitConeFloorChordsStatement.{u, uE} E

/-- Ledger `T3.Endpoint` (label `OriginalStoppingPairEndpointStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointStatement`. -/
abbrev SK.T3_Endpoint.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointStatement.{u, uE}

/-- Ledger `T3.Normalization` (label `TwoSplitInteriorPoleNormalizationStatement`, no TeX line (T3
child)). Pins `RicciFlow.Bamler.Structure.TwoSplitInteriorPoleNormalizationStatement`. -/
abbrev SK.T3_Normalization.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.TwoSplitInteriorPoleNormalizationStatement.{u, uE} E

/-- Ledger `T3.PassingPoint` (label `PassingPointSplittingStaticStatement`, no TeX line (T3
child)). Pins `RicciFlow.Bamler.Structure.PassingPointSplittingStaticStatement`. -/
abbrev SK.T3_PassingPoint.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.PassingPointSplittingStaticStatement.{u, uE} E

/-- Ledger `T3.FiberPoints` (label `TwoSplitConeFiberPointsStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.TwoSplitConeFiberPointsStatement`. -/
abbrev SK.T3_FiberPoints.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.TwoSplitConeFiberPointsStatement.{u, uE} E

/-- Ledger `T3.Selector` (label `ClosedRowAttainedAreaSelectorStatement`, no TeX line (T3 child)).
Pins `RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorStatement`. -/
abbrev SK.T3_Selector.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorStatement.{u, uE}

/-- Ledger `T3.GramPointOsc` (label `SliceChartGramPointOscillationStatement`, no TeX line (T3
child)). Pins `RicciFlow.Bamler.Structure.SliceChartGramPointOscillationStatement`. -/
abbrev SK.T3_GramPointOsc.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartGramPointOscillationStatement.{u, uE}

/-- Ledger `T3.GramPointMass` (label `SliceChartGramPointKernelMassStatement`, no TeX line (T3
child)). Pins `RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassStatement`. -/
abbrev SK.T3_GramPointMass.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassStatement.{u, uE}

/-- Ledger `T3.PushforwardIBP` (label `ClosedRowWeightedPushforwardDerivativeStatement`, no TeX
line (T3 child)). Pins
`RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardDerivativeStatement`. -/
abbrev SK.T3_PushforwardIBP.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardDerivativeStatement.{u, uE}

end RicciFlow.Bamler.Skeleton

/-! ## Revision SK2 additions (appended; SK1 declarations above are unchanged) -/

namespace RicciFlow.Bamler.Skeleton

/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984), receiver form; excluded from
SK1 (receiver copies then untracked), added in SK2. Pins
`RicciFlow.VolumeDichotomy.BamlerUnitSplitStaticStatement`. -/
abbrev SK.Prop17_1_BamlerUnitSplitStatic.{uE, uN}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] : Prop :=
  RicciFlow.VolumeDichotomy.BamlerUnitSplitStaticStatement.{uE, uN} E N

/-- SK2 node `T3.ClosedRowAttainedAreaOfNormalizedRowsStatement` (normalized-row variant of
`T3.Area`, no TeX line (T3 child)). Pins
`RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfNormalizedRowsStatement`. -/
abbrev SK.T3_ClosedRowAttainedAreaOfNormalizedRowsStatement.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfNormalizedRowsStatement.{u, uE}

/-- SK2 node `T3.SliceChartGramPointKernelPointwiseLowerStatement` (local Gaussian kernel lower
bound, child of `T3.GramPointMass`, no TeX line (T3 child)). Pins
`RicciFlow.Bamler.Structure.SliceChartGramPointKernelPointwiseLowerStatement`. -/
abbrev SK.T3_SliceChartGramPointKernelPointwiseLowerStatement.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartGramPointKernelPointwiseLowerStatement.{u, uE}

/-- SK2 node `T3.EpsRegCodimTwoDomainStatement` (`Prop_eps_reg_codim_2`, TeX line 5862, on
closed unit sources with the window condition; T3 child). Pins
`RicciFlow.Bamler.Structure.EpsRegCodimTwoDomainStatement`. -/
abbrev SK.T3_EpsRegCodimTwoDomainStatement.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.EpsRegCodimTwoDomainStatement.{u, uE} E

/-- SK2 node `T3.WorkingAssumptionStatement` (`Aspt_working_ass`, TeX line 4581, on closed unit
sources; T3 child). Pins `RicciFlow.Bamler.Structure.WorkingAssumptionStatement`. -/
abbrev SK.T3_WorkingAssumptionStatement.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.WorkingAssumptionStatement.{u, uE} E Δ

/-- SK2 node `T3.SplitConeLimitStatement` (cone layer of the shared engine,
`Thm_limit_from_almost_cone`, TeX line 5742; T3 child). Pins
`RicciFlow.Bamler.Structure.SplitConeLimitStatement`. -/
abbrev SK.T3_SplitConeLimitStatement.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.SplitConeLimitStatement.{u, uE} E k m Δ

end RicciFlow.Bamler.Skeleton

/-! ## Revision SK3 additions (appended; SK1 and SK2 declarations above are unchanged) -/

namespace RicciFlow.Bamler.Skeleton

/-- Ledger `Prop16.1` (label `Prop_eps_reg_codim_2`, TeX line 5862), canonical frame. SK3. Pins
`RicciFlow.Bamler.Structure.CanonicalCodimTwoRegularity`. -/
abbrev SK.Prop16_1_Canonical.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CanonicalCodimTwoRegularity.{u} n

/-- T3 child of `Prop16.1` (WLOG `r = 1`; TeX 5862 proof, first line). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoScaleNormalizationStatement`. -/
abbrev SK.T3_CodimTwoScaleNormalization.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoScaleNormalizationStatement.{u} n

/-- T3 child of `Prop16.1` (`Cl_eps_static`, TeX line 5900). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoAlmostStaticStatement`. -/
abbrev SK.T3_CodimTwoAlmostStatic.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoAlmostStaticStatement.{u} n

/-- T3 child of `T3.CodimTwoAlmostStatic` (TeX lines 5910–5914). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarStatement`. -/
abbrev SK.T3_CodimTwoFlatLimitScalar.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarStatement.{u} n

/-- T3 child of `Prop16.1` (static cone contradiction, TeX lines 5915–5976). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoStaticConeContradictionStatement`. -/
abbrev SK.T3_CodimTwoStaticConeContradiction.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoStaticConeContradictionStatement.{u} n

/-- T3 child of `T3.CodimTwoStaticConeContradiction` (selfsimilar rescaling). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoSelfsimilarRescalingStatement`. -/
abbrev SK.T3_CodimTwoSelfsimilarRescaling.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoSelfsimilarRescalingStatement.{u} n

/-- T3 child of `T3.CodimTwoStaticConeContradiction` (cone slice limit, structure
`CodimTwoConeSlice`). SK3. Pins `RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatement`. -/
abbrev SK.T3_CodimTwoConeSliceLimit.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatement.{u} n

/-- T3 child of `T3.CodimTwoStaticConeContradiction` (half-space degree). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeStatement`. -/
abbrev SK.T3_CodimTwoHalfSpaceDegree.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeStatement.{u} n

/-- T3 child of `Prop16.1` (model transport `E ≃ ℝⁿ`, implementational). SK3. Pins
`RicciFlow.Bamler.Structure.CodimTwoModelTransportStatement`. -/
abbrev SK.T3_CodimTwoModelTransport.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoModelTransportStatement.{u} E n

/-- T3 child of `Prop16.1` (Ricci flow up to the final pole time). SK3. Pins
`RicciFlow.Bamler.Structure.PoleRicciFlowExtensionStatement`. -/
abbrev SK.T3_PoleRicciFlowExtension.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.PoleRicciFlowExtensionStatement.{u} E

/-- Ledger `Prop16.1` (label `Prop_eps_reg_codim_2`, TeX line 5862), receiver binders at `n = 4`,
unit scale. SK3. Pins `RicciFlow.Bamler.Structure.ClosedPastThreeSplitUnitRegularityStatement`. -/
abbrev SK.Prop16_1_ClosedPastThreeSplitUnit.{uE, uN}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] : Prop :=
  RicciFlow.Bamler.Structure.ClosedPastThreeSplitUnitRegularityStatement E N

/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984), every scale, window ⊆ domain. SK3.
Pins `RicciFlow.Bamler.Structure.Prop171Statement`. -/
abbrev SK.Prop17_1_Statement.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.Prop171Statement.{u} E

/-- T3 child of `Prop17.1` (one-coordinate static radius bound at every scale). SK3. Pins
`RicciFlow.Bamler.Structure.OneSplitStaticRadiusBoundAllScales`. -/
abbrev SK.T3_OneSplitStaticRadiusBoundAllScales.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : ℝ) : Prop :=
  RicciFlow.Bamler.Structure.OneSplitStaticRadiusBoundAllScales.{u} E A

/-- T3 node (two-coordinate static radius bound at every scale, Prop 17.3 every-scale form). SK3.
Pins `RicciFlow.Bamler.Structure.TwoSplitStaticRadiusBoundAllScales`. -/
abbrev SK.T3_TwoSplitStaticRadiusBoundAllScales.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : ℝ) : Prop :=
  RicciFlow.Bamler.Structure.TwoSplitStaticRadiusBoundAllScales.{u} E A

/-- T3 child `T3.ConeEngine.TimeShift` of `T3.ConeEngine`. SK3. Pins
`RicciFlow.Bamler.Structure.SplitConeLimitTimeShiftStatement`. -/
abbrev SK.T3_SplitConeLimitTimeShift.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.SplitConeLimitTimeShiftStatement.{u} E k m Δ

/-- T3 child `T3.ConeEngine.AlmostCone` of `T3.ConeEngine` (TeX line 5742). SK3. Pins
`RicciFlow.Bamler.Structure.SplitConeLimitOfPairLimitStatement`. -/
abbrev SK.T3_SplitConeLimitOfPairLimit.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.SplitConeLimitOfPairLimitStatement.{u} E k m Δ

/-- T3 sub-child 1 (revised, row-side maximality) of `T3.ConeEngine.AlmostCone`. SK3. Pins
`RicciFlow.Bamler.Structure.RowMaximalStaticSliceStatement`. -/
abbrev SK.T3_RowMaximalStaticSlice.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowMaximalStaticSliceStatement.{u} E k Δ

/-- T3 sub-child 2 of `T3.ConeEngine.AlmostCone`. SK3. Pins
`RicciFlow.Bamler.Structure.RadialIdentitiesStatement`. -/
abbrev SK.T3_RadialIdentities.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RadialIdentitiesStatement.{u} E k

/-- T3 sub-child 3 (revised, row-side, `k ≤ 3`; TeX line 5776) of `T3.ConeEngine.AlmostCone`. SK3.
Pins `RicciFlow.Bamler.Structure.RowProperShellsStatement`. -/
abbrev SK.T3_RowProperShells.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowProperShellsStatement.{u} E k Δ

/-- T3 sub-child 4 of `T3.ConeEngine.AlmostCone`. SK3. Pins
`RicciFlow.Bamler.Structure.HessianConeStructureStatement`. -/
abbrev SK.T3_HessianConeStructure.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.HessianConeStructureStatement.{u} E k m

/-- T3 node E2″ (centred static two-split limit, for `Lem17.64`), as stated. SK3. Pins
`RicciFlow.Bamler.Structure.CentredSplitStaticLimitStatement`. -/
abbrev SK.T3_CentredSplitStaticLimit.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.CentredSplitStaticLimitStatement.{u} E

/-- T3 child of `T3.GramPointOsc` (time derivative of the gradient pairing). SK3. Pins
`RicciFlow.Bamler.Structure.SliceChartGramTimeDerivativeStatement`. -/
abbrev SK.T3_GramTimeDerivative.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartGramTimeDerivativeStatement.{u, uE}

/-- T3 child of `T3.GramPointOsc` (interior derivatives on a window). SK3. Pins
`RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeWindowStatement`. -/
abbrev SK.T3_InteriorDerivativeWindow.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeWindowStatement.{u, uE}

/-- T3 child of `T3.UniformChart` (static Riemannian chart). SK3. Pins
`RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannianStatement`. -/
abbrev SK.T3_UniformChartRiemannian.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannianStatement.{u, uE}

/-- T3 node `T3.SelectorRows` (selector directly on the Prop 17.3 rows). SK3. Pins
`RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorRowsStatement`. -/
abbrev SK.T3_SelectorRows.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorRowsStatement.{u, uE}

/-- T3 child of `T3.FactorTenImprovement` (TeX line 7150 step). SK3. Pins
`RicciFlow.Bamler.Structure.FactorTenEntropyScaleStatement`. -/
abbrev SK.T3_FactorTenEntropyScale.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.FactorTenEntropyScaleStatement.{u} E

/-- Ledger `Lem12.4` (label `Lem_almost_linear_Gaussian`). SK3. Pins
`RicciFlow.Bamler.Structure.Lem124Statement`. -/
abbrev SK.Lem12_4.{uE, uH, uM} : Prop :=
  RicciFlow.Bamler.Structure.Lem124Statement.{uE, uH, uM}

end RicciFlow.Bamler.Skeleton

/-! ## Revision SK4 additions (appended; SK1, SK2 and SK3 declarations above are unchanged) -/

namespace RicciFlow.Bamler.Skeleton

/-- T3 child of `T3.FactorTenEntropyScale` (the factor-ten entropy step at `r = 1`, TeX line 7150).
SK4. Pins `RicciFlow.Bamler.Structure.FactorTenEntropyScaleUnitStatement`. -/
abbrev SK.T3_FactorTenEntropyScaleUnit.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.FactorTenEntropyScaleUnitStatement.{u} E

/-- T3 child of `T3.FactorTenEntropyScale` (unit scale ⇒ every scale; parabolic rescaling,
implementational). SK4. Pins `RicciFlow.Bamler.Structure.FactorTenEntropyScaleScalingStatement`. -/
abbrev SK.T3_FactorTenEntropyScaleScaling.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.FactorTenEntropyScaleScalingStatement.{u} E

/-- T3 node E2″ with vanishing limit entropy (add-only extension of `T3.CentredSplitStaticLimit`,
TeX line 7150 last step). SK4. Pins
`RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitStatement`. -/
abbrev SK.T3_CentredSplitStaticEntropyLimit.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitStatement.{u} E

/-- T3 child of `T3.ConeEngine.RadialIdentities` (pointwise Hessian identity `∇²q∞ = 2(g∞ - Σ dyₐ ⊗
dyₐ)`). SK4. Pins `RicciFlow.Bamler.Structure.RadialHessianLimitStatement`. -/
abbrev SK.T3_RadialHessianLimit.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RadialHessianLimitStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RadialIdentities` (energy identity, Gaussian test form). SK4. Pins
`RicciFlow.Bamler.Structure.RadialEnergyTestStatement`. -/
abbrev SK.T3_RadialEnergyTest.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RadialEnergyTestStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RadialIdentities` (pairing identity, Gaussian test form). SK4. Pins
`RicciFlow.Bamler.Structure.RadialPairingTestStatement`. -/
abbrev SK.T3_RadialPairingTest.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RadialPairingTestStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RadialIdentities` (unit coordinate gradients; proved). SK4. Pins
`RicciFlow.Bamler.Structure.CoordinateUnitGradientStatement`. -/
abbrev SK.T3_CoordinateUnitGradient.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CoordinateUnitGradientStatement.{u} E k

/-- T3 child 1 of `T3.ConeEngine.HessianConeStructure` (link `{q = 1, y = 0}` and cone map). SK4.
Pins `RicciFlow.Bamler.Structure.HessianConeChartStatement`. -/
abbrev SK.T3_HessianConeChart.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.HessianConeChartStatement.{u} E k m

/-- T3 child 2 of `T3.ConeEngine.HessianConeStructure` (Einstein link `Ric_N = (m - 1) g_N`). SK4.
Pins `RicciFlow.Bamler.Structure.ConeLinkEinsteinStatement`. -/
abbrev SK.T3_ConeLinkEinstein.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.ConeLinkEinsteinStatement.{u} E k m

/-- T3 child 3 of `T3.ConeEngine.HessianConeStructure` (cone measure). SK4. Pins
`RicciFlow.Bamler.Structure.ConeMeasureStatement`. -/
abbrev SK.T3_ConeMeasure.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.ConeMeasureStatement.{u} E k m

/-- T3 child 4 of `T3.ConeEngine.HessianConeStructure` (link orientation). SK4. Pins
`RicciFlow.Bamler.Structure.ConeLinkOrientationStatement`. -/
abbrev SK.T3_ConeLinkOrientation.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.ConeLinkOrientationStatement.{u} E k m

/-- T3 child of `T3.UniformChartRiemannian` (exponential normal chart; proved). SK4. Pins
`RicciFlow.Bamler.Structure.SliceChartNormalChartStatement`. -/
abbrev SK.T3_SliceChartNormalChart.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartNormalChartStatement.{u, uE}

/-- T3 child of `T3.UniformChartRiemannian` (normal-coordinate oscillation of `D(f ∘ exp_x ∘ L)`
under `|Rm| ≤ r⁻²`). SK4. Pins `RicciFlow.Bamler.Structure.SliceChartNormalOscillationStatement`. -/
abbrev SK.T3_SliceChartNormalOscillation.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SliceChartNormalOscillationStatement.{u, uE}

end RicciFlow.Bamler.Skeleton

-- SK4 additions, second batch (HEAD f6984cc81, df60aa5ce, 9cc27625c)

namespace RicciFlow.Bamler.Skeleton

/-- T3 child of `T3.ConeEngine.RowProperShells` (staticity at re-pointed row points). SK4. Pins
`RicciFlow.Bamler.Structure.RowStaticPropagationStatement`. -/
abbrev SK.T3_RowStaticPropagation.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowStaticPropagationStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowProperShells` (`(k + 1)`-splitting at re-pointed rows;
`Prop_extending_splitting_maps_almost_radial`). SK4. Pins
`RicciFlow.Bamler.Structure.RowRadialSplittingStatement`. -/
abbrev SK.T3_RowRadialSplitting.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowRadialSplittingStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowProperShells` (uniform entropy floor at re-pointed rows). SK4.
Pins `RicciFlow.Bamler.Structure.RowEntropyFloorStatement`. -/
abbrev SK.T3_RowEntropyFloor.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowEntropyFloorStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowProperShells` (limit-side shell compactness from `IsRowMaximal`;
proved). SK4. Pins `RicciFlow.Bamler.Structure.RowShellCompactnessStatement`. -/
abbrev SK.T3_RowShellCompactness.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowShellCompactnessStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowProperShells` (a point with `q = 1`, `y = 0`). SK4. Pins
`RicciFlow.Bamler.Structure.RowUnitLinkStatement`. -/
abbrev SK.T3_RowUnitLink.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowUnitLinkStatement.{u} E k

/-- T3 child of `T3.CodimTwoFlatLimitScalar` (good regions with `|R| ≤ ε` over the band; TeX
5910–5914). SK4. Pins `RicciFlow.Bamler.Structure.CodimTwoGoodRegionStatement`. -/
abbrev SK.T3_CodimTwoGoodRegion.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoGoodRegionStatement.{u} n

/-- T3 child of `Prop16.1` in the model `E` (generic form of `T3.CodimTwoFlatLimitScalar`). SK4.
Pins `RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarStatementGen`. -/
abbrev SK.T3_CodimTwoFlatLimitScalarGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarStatementGen.{u} E n

/-- T3 child of `Prop16.1` in the model `E` (generic form of `T3.CodimTwoConeSliceLimit`). SK4. Pins
`RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatementGen`. -/
abbrev SK.T3_CodimTwoConeSliceLimitGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitStatementGen.{u} E n

/-- T3 child of `Prop16.1` in the model `E` (generic form of `T3.CodimTwoHalfSpaceDegree`). SK4.
Pins `RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeStatementGen`. -/
abbrev SK.T3_CodimTwoHalfSpaceDegreeGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeStatementGen.{u} E n

/-- Ledger `Prop16.1` (label `Prop_eps_reg_codim_2`, TeX line 5862) in the model `E`, every scale.
SK4. Pins `RicciFlow.Bamler.Structure.CanonicalCodimTwoRegularityGen`. -/
abbrev SK.Prop16_1_CanonicalGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CanonicalCodimTwoRegularityGen.{u} E n

/-- Ledger `Prop16.1`, uniform native form on `E` (source of truth for the receiver and
closed-unit-source forms). SK4. Pins `RicciFlow.Bamler.Structure.NativeCodimTwoRegularity`. -/
abbrev SK.Prop16_1_Native.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  RicciFlow.Bamler.Structure.NativeCodimTwoRegularity.{u} E

end RicciFlow.Bamler.Skeleton

/-! ## Revision SK5 additions (appended; SK1–SK4 declarations above are unchanged) -/

namespace RicciFlow.Bamler.Skeleton

/-- T3 child 1 of `T3.CodimTwoHalfSpaceDegree` (mod-2 degree: a.e. fibre of a smooth map
`M → ℝ × ℝᵏ`, `k + 1 = n`, is finite of even cardinality; 902ccd6b4). SK5. Pins
`RicciFlow.Bamler.Structure.SmoothMapEvenFiberStatement`. -/
abbrev SK.T3_SmoothMapEvenFiber.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SmoothMapEvenFiberStatement.{u, uE}

/-- T3 child 2 of `T3.CodimTwoHalfSpaceDegree` (area inequality with Hadamard; 902ccd6b4). SK5. Pins
`RicciFlow.Bamler.Structure.SmoothMapImageVolumeStatement`. -/
abbrev SK.T3_SmoothMapImageVolume.{u, uE} : Prop :=
  RicciFlow.Bamler.Structure.SmoothMapImageVolumeStatement.{u, uE}

/-- T3 child of `T3.CodimTwoConeSliceLimit` (family of cone charts, Thm_limit_from_almost_cone at
`k = n − 1`; 8fda15f7b). SK5. Pins `RicciFlow.Bamler.Structure.CodimTwoConeFamilyStatement`. -/
abbrev SK.T3_CodimTwoConeFamily.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeFamilyStatement.{u} n

/-- Generic-model T3 child of `T3.CodimTwoConeSliceLimitGen` (family of cone charts,
Thm_limit_from_almost_cone at `k = n − 1`; 8fda15f7b). SK5. Pins
`RicciFlow.Bamler.Structure.CodimTwoConeFamilyStatementGen`. -/
abbrev SK.T3_CodimTwoConeFamilyGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeFamilyStatementGen.{u} E n

/-- T3 child of `T3.CodimTwoConeSliceLimit` (tightness of uncontrolled mass; 8fda15f7b). SK5. Pins
`RicciFlow.Bamler.Structure.CodimTwoConeTightnessStatement`. -/
abbrev SK.T3_CodimTwoConeTightness.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeTightnessStatement.{u} n

/-- Generic-model T3 child of `T3.CodimTwoConeSliceLimitGen` (tightness of uncontrolled mass;
8fda15f7b). SK5. Pins `RicciFlow.Bamler.Structure.CodimTwoConeTightnessStatementGen`. -/
abbrev SK.T3_CodimTwoConeTightnessGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeTightnessStatementGen.{u} E n

/-- T3 child of `T3.CodimTwoConeSliceLimit` (slice gradient bounds, Prop_properties_splitting_map
(a); 8fda15f7b). SK5. Pins `RicciFlow.Bamler.Structure.CodimTwoSliceGradientBoundStatement`. -/
abbrev SK.T3_CodimTwoSliceGradientBound.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoSliceGradientBoundStatement.{u} n

/-- Generic-model T3 child of `T3.CodimTwoConeSliceLimitGen` (slice gradient bounds,
Prop_properties_splitting_map (a); 8fda15f7b). SK5. Pins
`RicciFlow.Bamler.Structure.CodimTwoSliceGradientBoundStatementGen`. -/
abbrev SK.T3_CodimTwoSliceGradientBoundGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoSliceGradientBoundStatementGen.{u} E n

/-- T3 child of `T3.CodimTwoConeSliceLimit` (`eq_vol_link`; proved; 8fda15f7b). SK5. Pins
`RicciFlow.Bamler.Structure.CodimTwoConeLinkVolumeStatement`. -/
abbrev SK.T3_CodimTwoConeLinkVolume.{u}
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeLinkVolumeStatement.{u} n

/-- Generic-model T3 child of `T3.CodimTwoConeSliceLimitGen` (`eq_vol_link`; proved; 8fda15f7b).
SK5. Pins `RicciFlow.Bamler.Structure.CodimTwoConeLinkVolumeStatementGen`. -/
abbrev SK.T3_CodimTwoConeLinkVolumeGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoConeLinkVolumeStatementGen.{u} E n

/-- Generic-model T3 child of `T3.CodimTwoFlatLimitScalarGen` (good regions; 87561a203). SK5. Pins
`RicciFlow.Bamler.Structure.CodimTwoGoodRegionStatementGen`. -/
abbrev SK.T3_CodimTwoGoodRegionGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoGoodRegionStatementGen.{u} E n

/-- Subsequence form of `T3.CodimTwoGoodRegionGen` (87561a203). SK5. Pins
`RicciFlow.Bamler.Structure.CodimTwoGoodRegionSubseqStatementGen`. -/
abbrev SK.T3_CodimTwoGoodRegionSubseqGen.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.CodimTwoGoodRegionSubseqStatementGen.{u} E n

/-- Ledger `Prop12.1` (weak to strong splitting maps) with SPACETIME closeness (14d602505). PARTIAL:
the source's sup-in-time closeness `Prop121SourceClosenessStatement` is refuted (REVISE, b065b2e30)
and not pinned. SK5. Pins `RicciFlow.Bamler.Structure.Prop121ClosenessStatement`. -/
abbrev SK.Prop12_1_Closeness.{uE, uH, uM} : Prop :=
  RicciFlow.Bamler.Structure.Prop121ClosenessStatement.{uE, uH, uM}

/-- Ledger `Lem12.8` (`Lem_improve_coordinate`) with spacetime closeness (3bdabe100); the source's
sup form `Lem128SourceStatement` is refuted (REVISE, b065b2e30) and not pinned. SK5. Pins
`RicciFlow.Bamler.Structure.Lem128Statement`. -/
abbrev SK.Lem12_8.{uE, uH, uM} : Prop :=
  RicciFlow.Bamler.Structure.Lem128Statement.{uE, uH, uM}

/-- T3 child of `Lem12.8` (Claim 12.14 in its proof; 3bdabe100). SK5. Pins
`RicciFlow.Bamler.Structure.Claim1214Statement`. -/
abbrev SK.T3_Claim12_14.{uE, uH, uM} : Prop :=
  RicciFlow.Bamler.Structure.Claim1214Statement.{uE, uH, uM}

/-- Ledger `Lem9.15` part (b), interior estimate at spatial order `m` on manifolds modelled on an
inner product space. SK5. Pins `Bamler.StdParabolic.StdParabolicInteriorModelAt`. -/
abbrev SK.Lem9_15b.{u, uE}
    (m : ℕ) : Prop :=
  _root_.Bamler.StdParabolic.StdParabolicInteriorModelAt.{u, uE} m

/-- T3 child of `Lem9.15` (b) at orders 2 and 3 (joint smoothness of `|∇²u|²`; ce2380fd4). SK5. Pins
`Bamler.StdParabolic.HessianJointSmoothStatement`. -/
abbrev SK.T3_HessianJointSmooth.{u, uE} : Prop :=
  _root_.Bamler.StdParabolic.HessianJointSmoothStatement.{u, uE}

/-- T3 child of `Lem9.15` (b) at orders 2 and 3 (`□|∇²u|² ≤ −2|∇³u|² + 4|Rm||∇²u|²` in every
dimension; ce2380fd4). POSSIBLY FALSE as stated (Lane B 21:13Z: the dimension-free constant 4 looks
false; a `C(n)` variant may be needed). Registered as stated. SK5. Pins
`Bamler.StdParabolic.HessianEvolutionStatement`. -/
abbrev SK.T3_HessianEvolution.{u, uE} : Prop :=
  _root_.Bamler.StdParabolic.HessianEvolutionStatement.{u, uE}

/-- T3 child of `Lem9.15` (b) at order 3 (`∃ C(n)` evolution of `|∇³u|²`; ce2380fd4). SK5. Pins
`Bamler.StdParabolic.ThirdOrderHeatStatement`. -/
abbrev SK.T3_ThirdOrderHeat.{u, uE} : Prop :=
  _root_.Bamler.StdParabolic.ThirdOrderHeatStatement.{u, uE}

/-- T3 child of `T3.ConeEngine.RadialIdentities` (time-window smooth convergence; a44c4e2e5). SK5.
Pins `RicciFlow.Bamler.Structure.RadialWindowConvergenceStatement`. -/
abbrev SK.T3_RadialWindowConvergence.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RadialWindowConvergenceStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RadialIdentities` (row-bound transfer to the window; a44c4e2e5). SK5.
Pins `RicciFlow.Bamler.Structure.RadialWindowTransferStatement`. -/
abbrev SK.T3_RadialWindowTransfer.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RadialWindowTransferStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowMaximalStaticSlice` (glued `C^∞` slice presentation; 04b5fefdc).
SK5. Pins `RicciFlow.Bamler.Structure.RowSlicePresentationStatement`. -/
abbrev SK.T3_RowSlicePresentation.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowSlicePresentationStatement.{u} E k Δ

/-- T3 child of `T3.ConeEngine.RowMaximalStaticSlice` (Ricci-flat slice limit; 04b5fefdc). SK5. Pins
`RicciFlow.Bamler.Structure.RowSliceRicciFlatStatement`. -/
abbrev SK.T3_RowSliceRicciFlat.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowSliceRicciFlatStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowMaximalStaticSlice` (local splitting off `ℝ^k`; 04b5fefdc). SK5.
Pins `RicciFlow.Bamler.Structure.RowSliceSplittingStatement`. -/
abbrev SK.T3_RowSliceSplitting.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowSliceSplittingStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowMaximalStaticSlice` (tail bound; 04b5fefdc). CIRCULAR as stated
(REVISE d0b776e55: obtainable only through Prop 17.1); superseded by `SK.T3_RowSliceTailWA`. SK5.
Pins `RicciFlow.Bamler.Structure.RowSliceTailStatement`. -/
abbrev SK.T3_RowSliceTail.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowSliceTailStatement.{u} E k

/-- T3 child of `T3.ConeEngine.RowMaximalStaticSlice` (tail bound under WA(Δ), `3 ≤ Δ`; add-only
replacement of `RowSliceTailStatement`, d0b776e55). SK5. Pins
`RicciFlow.Bamler.Structure.RowSliceTailWAStatement`. -/
abbrev SK.T3_RowSliceTailWA.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k Δ : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowSliceTailWAStatement.{u} E k Δ

/-- T3 child of `T3.ConeEngine.RowStaticPropagation` (scalar curvature at chart images; d0b776e55).
SK5. Pins `RicciFlow.Bamler.Structure.RowChartScalarConvergenceStatement`. -/
abbrev SK.T3_RowChartScalarConvergence.{u, uE}
    (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.RowChartScalarConvergenceStatement.{u} E k

/-- T3 child of `T3.ConeEngine.ConeLinkOrientation` (immersed thickening of a link is orientable;
d0b776e55). SK5. Pins `RicciFlow.Bamler.Structure.ImmersedThickeningOrientationStatement`. -/
abbrev SK.T3_ImmersedThickeningOrientation.{uL, uF, uG, uN} : Prop :=
  RicciFlow.Bamler.Structure.ImmersedThickeningOrientationStatement.{uL, uF, uG, uN}

/-- T3 child of `T3.ConeEngine.ConeLinkOrientation` (charts eventually immersive; proved,
d0b776e55). SK5. Pins `RicciFlow.Bamler.Structure.SplitStaticChartImmersionStatement`. -/
abbrev SK.T3_SplitStaticChartImmersion.{v, vE}
    (E : Type vE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : Prop :=
  RicciFlow.Bamler.Structure.SplitStaticChartImmersionStatement.{v, vE} E k

end RicciFlow.Bamler.Skeleton
