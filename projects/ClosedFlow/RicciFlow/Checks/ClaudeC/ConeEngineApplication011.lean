/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.ConeEngineApplication008
import RicciFlow.Bamler.Structure.Prop173EntropyVanishing
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice
import RicciFlow.Bamler.Structure.ConeLimitRowSliceTail
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Bamler.Structure.ConeLimitRadialTransfer
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting
import RicciFlow.Bamler.Structure.ConeLimitRowShellTransport
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMass
import RicciFlow.Bamler.Structure.ConeLimitRowEntropyFloor
import RicciFlow.Bamler.Structure.ConeLimitUnitLink
import RicciFlow.Bamler.Structure.ConeLimitConeLinkMeasure
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation

/-! # Application 011: the h17 slot over the current smallest set of open children

Prop 17.3 is supplied by Lane A's `prop173_frontier_goodCone` (degree child discharged,
E2″ reduced to `CentredEntropyVanishingLimitStatement`), and the codimension-two domain by
`epsRegCodimTwoDomain_frontierGoodCone`. The four row-maximal almost-cone steps at
`(k, m, Δ) = (1, 2, 3)` are expanded through their proved closures; the proved leaves
(`rowEntropyFloor`, `rowUnitLink`, `rowShellTransport`, `rowShellCompactness`,
`coneLinkEinstein`, `coneMeasure`) are discharged. The remaining hypotheses are exactly
the open children.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy

/-- The receiving h17 slot over the current open children. -/
theorem bamlerUnitSplitStaticStatement_of_goodCone_openChildren
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    -- Lane A: Prop 17.3 frontier and codimension two
    (hChart : SelectedFiberSliceChartStatement.{max u uE, uE})
    (hGood : CodimTwoGoodRegionStatementGen.{max u uE} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{max u uE} E 4)
    (hLim : CentredEntropyVanishingLimitStatement.{max u uE} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{max u uE} E)
    -- row-maximal slice
    (hpres : RowSlicePresentationStatement.{max u uE} E 1 3)
    (hric : RowSliceRicciFlatStatement.{max u uE} E 1)
    (hsplit : RowSliceSplittingStatement.{max u uE} E 1)
    (hradTail : RowSliceRadiusTailWAStatement.{max u uE} E 3)
    -- radial identities
    (hwin : RadialWindowConvergenceStatement.{max u uE} E 1)
    (hdlim : RadialWindowDefectLimitStatement.{max u uE} E 1)
    (hdcont : RadialWindowDefectContinuityStatement.{max u uE} E 1)
    -- proper shells
    (hscalar : RowChartScalarConvergenceRowsStatement.{max u uE} E 1)
    (hlow : RowShellParabolicRadialLowerStatement.{max u uE} E 1)
    (hconc : RowShellKernelConcentrationStatement.{max u uE} E 1)
    -- Hessian cone
    (hconeChart : HessianConeChartStatement.{max u uE} E 1 2)
    (hthick : ImmersedThickeningOrientationStatement.{max u uE, 0, uE, max u uE}) :
    BamlerUnitSplitStaticStatement E N := by
  intro _ _ hdim
  have hT : RadialWindowTransferStatement.{max u uE} E 1 :=
    radialWindowTransfer_of_children hdlim hdcont
  exact bamlerUnitSplitStaticStatement_of_prop173_rowAlmostConeSteps
    (prop173_frontier_goodCone hdim hChart hGood hConeLimG hLim hCharts)
    (epsRegCodimTwoDomain_frontierGoodCone hdim hGood hConeLimG)
    (rowMaximalStaticSlice_of_childrenWA le_rfl hpres hric hsplit
      (rowSliceTailWA_of_children hradTail))
    (radialIdentities_of_children (radialHessianLimit_of_children hwin hT)
      (radialEnergyTest_of_children hwin hT) (radialPairingTest_of_children hwin hT))
    (rowProperShells_of_children (rowStaticPropagation_of_scalarConvergenceRows hscalar)
      (rowRadialSplitting_of_children (rowShellTransport 1)
        (rowShellRadialMass_of_children hlow hconc))
      (rowEntropyFloor 1) rowShellCompactness rowUnitLink)
    (hessianConeStructure_of_children hconeChart (coneLinkEinstein 1 2) (coneMeasure 1 2)
      (coneLinkOrientation_of_thickening hthick))
    hdim

end RicciFlow.VolumeDichotomy
