/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeChartsBootstrapProof
import RicciFlow.Bamler.Structure.ChartCoresAssembly
import RicciFlow.Bamler.Structure.ConeLimitRowSlicePresentation
import RicciFlow.Bamler.Structure.ConeLimitRowSliceDiagonalCharts
import RicciFlow.Bamler.Structure.ConeLimitRowSliceChartCovers
import RicciFlow.Bamler.Structure.ConeLimitRowSliceGoodPoints
import RicciFlow.Bamler.Structure.ConeLimitRowSliceRicciFlat
import RicciFlow.Bamler.Structure.ConeLimitRowSliceSplitting
import RicciFlow.Bamler.Structure.ConeLimitRowSliceCoordinateBounds
import RicciFlow.Bamler.Structure.ConeLimitRowSliceLimitIdentities
import RicciFlow.Bamler.Structure.ConeLimitRowSliceWindowIdentities
import RicciFlow.Bamler.Structure.ConeLimitRowSliceChartChildren
import RicciFlow.Bamler.Structure.ConeLimitParallelSplitClosed
import RicciFlow.Bamler.Structure.ConeLimitRowSliceTail
import RicciFlow.Bamler.Structure.ConeLimitRowSliceRadiusTailWA
import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowConvergence
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowBounds
import RicciFlow.Bamler.Structure.ConeLimitRadialTransfer
import RicciFlow.Bamler.Structure.ConeLimitRadialDefects
import RicciFlow.Bamler.Structure.ConeLimitRadialChartConvergence
import RicciFlow.Bamler.Structure.ConeLimitRadialChartDensity
import RicciFlow.Bamler.Structure.ConeLimitRadialChartIntegrand
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting
import RicciFlow.Bamler.Structure.ConeLimitRowShellTransport
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMass
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMassChildren
import RicciFlow.Bamler.Structure.ConeLimitRowCutoff
import RicciFlow.Bamler.Structure.ConeLimitRowEntropyFloor
import RicciFlow.Bamler.Structure.ConeLimitUnitLink
import RicciFlow.Bamler.Structure.ConeLimitHessianCone
import RicciFlow.Bamler.Structure.ConeLimitHessianConeChart
import RicciFlow.Bamler.Structure.ConeLimitUnitLinkManifold
import RicciFlow.Bamler.Structure.ConeLimitRadialTranslationFlow
import RicciFlow.Bamler.Structure.ConeLimitRadialFieldsCommute
import RicciFlow.Bamler.Structure.ConeLimitConeFlowIsometryClosed
import RicciFlow.Bamler.Structure.ConeLimitConeLinkMeasure
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation
import RicciFlow.Bamler.Structure.ConeLimitImmersedThickeningOrientation

/-! # The `Δ = 3` bootstrap (`hBoot`) over its four open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof that `Prop_eps_reg_codim_4_weaker`
implies `Prop_reg_codim_4` (lines 6011–6044), the step at lines 6033–6036: "By
Proposition~\ref{Prop_eps_reg_codim_2} and since we assumed
Proposition~\ref{Prop_eps_reg_codim_4_weaker}, we may apply
Theorems~\ref{Thm_SS_dimension_bound_limit}
and \ref{Thm_limit_from_almost_cone} for `Δ = 3`."

**Headline.** `coneChartsOfWorkingAssumptionThree_of_openLeaves` proves the frozen
`ConeChartsOfWorkingAssumptionThreeStatement` (of `Cor172Chain`) through the row route
`coneChartsOfWorkingAssumptionThree_of_rowChildren` at `(k, m, Δ) = (1, 2, 3)`. Every node of
that route is discharged by an already proved closure except four pre-existing named leaves:

* `RowSliceChartCoreStatement ℝ⁴ 1 3` (Bamler II Theorem 9.31 on `ℛ*`, with Theorem 9.58);
* `RowSliceCoreLocalChartsStatement ℝ⁴ 1 3` (local surjectivity of the charts);
* `RowSlicePointKernelLimitStatement ℝ⁴ 1 3` (a kernel limit of good row points is the kernel
  of a point);
* `RicciFlow.Analysis.Manifold.CommutingFlowActionStatement` (commuting complete fields give a
  smooth `ℝ^ι`-action; Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 9).

The "why true" of each is the docstring at its definition. None of them uses Section 15 at
`Δ = 4`, Proposition 17.1 or Corollary 17.2: the first three concern Bamler II's smooth
convergence on `ℛ*` for the given rows, and the fourth is generic differential topology. The
working assumption enters only at `Δ = 3`, as the explicit hypothesis of the frozen statement
(through `rowSliceRadiusTailWA`, the finite-flow `Prop_cover_sublevel_tdrrm`).
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The row-maximal static slice over the three row-slice leaves.** At `Δ = 3`, through
`rowMaximalStaticSlice_of_childrenWA`; the Ricci flatness, splitting and tail children are
proved (`rowSliceRicciFlat`, `rowSliceSplitting_of_children`, `rowSliceRadiusTailWA`). -/
theorem rowMaximalStaticSlice_of_rowSliceLeaves {k : ℕ}
    (hcore : RowSliceChartCoreStatement.{u} E k 3)
    (hloc : RowSliceCoreLocalChartsStatement.{u} E k 3)
    (hker : RowSlicePointKernelLimitStatement.{u} E k 3) :
    RowMaximalStaticSliceStatement.{u} E k 3 := by
  have hconj := parabolicInteriorChartBoundConjugate.{u} (E := E)
  have hcb := parabolicInteriorChartBound.{u} (E := E)
  have hdef : RowSliceWindowDefectLimitStatement.{u} E k :=
    rowSliceWindowDefectLimit_of_children RowSliceChart.rowSliceChartMeasure
      RowSliceChart.rowSliceChartIntegrand
  exact rowMaximalStaticSlice_of_childrenWA le_rfl
    (rowSlicePresentation_of_diagonalCharts
      (rowSliceDiagonalCharts_of_children hcore
        (rowSliceChartCovers_of_children
          (rowSliceGoodPointsSubconverge_of_pointKernelLimit hker) hloc)))
    rowSliceRicciFlat
    (rowSliceSplitting_of_children (rowSliceCoordinateBounds_of_core hcb hconj)
      (rowSliceCoordinateLimitIdentities_of_children hcb hconj
        (rowSliceWindowHessian_of_children hdef) (rowSliceWindowGram_of_children hdef))
      (parallelCoordinatesLocalSplit k))
    (rowSliceTailWA_of_children rowSliceRadiusTailWA)

/-- The time-window convergence of the radial data, proved. -/
theorem radialWindowConvergence_proved {k : ℕ} : RadialWindowConvergenceStatement.{u} E k :=
  radialWindowConvergence_of_children
    (radialWindowPotentialBounds_of_core (parabolicInteriorChartBoundConjugate (E := E)))
    (radialWindowCoordinateBounds_of_core (parabolicInteriorChartBound (E := E))
      (parabolicInteriorChartBoundConjugate (E := E)))

/-- The transfer of the radial defects to the limit, proved. -/
theorem radialWindowTransfer_proved {k : ℕ} : RadialWindowTransferStatement.{u} E k :=
  radialWindowTransfer_of_children
    (radialWindowDefectLimit_of_children
      (radialWindowChartConvergence_of_children RadialChartDensity.radialChartDensity
        RadialChartIntegrand.radialChartIntegrand))
    radialWindowDefectContinuity

/-- **The radial identities, proved** (sub-child 2 of `Thm_limit_from_almost_cone`). -/
theorem radialIdentities_proved {k : ℕ} : RadialIdentitiesStatement.{u} E k :=
  radialIdentities_of_pointwise
    (radialHessianLimit_of_children radialWindowConvergence_proved radialWindowTransfer_proved)
    (radialEnergyLimit_of_tests
      (radialEnergyTest_of_children radialWindowConvergence_proved radialWindowTransfer_proved))
    (radialPairingLimit_of_tests
      (radialPairingTest_of_children radialWindowConvergence_proved radialWindowTransfer_proved))

/-- **The row proper shells, proved** (sub-child 3, source line 5776). -/
theorem rowProperShells_proved {k Δ : ℕ} : RowProperShellsStatement.{u} E k Δ :=
  rowProperShells_of_children
    (rowStaticPropagation_of_scalarConvergenceRows rowChartScalarConvergenceRows)
    (rowRadialSplitting_of_children (rowShellTransport k)
      (rowShellRadialMass_of_children
        (rowShellParabolicRadialLower_of_radialWindow radialWindowConvergence_proved)
        (rowShellKernelConcentration_of_cutoff rowCutoffLaplacian)))
    (rowEntropyFloor k) rowShellCompactness rowUnitLink

/-- **Hessian ⇒ cone over the commuting-flow action** (sub-child 4). The link manifold, the
bracket identities and the isometry identity, the link curvature, the cone measure and the
link orientation are proved; only the generic commuting-flow action is open. -/
theorem hessianConeStructure_of_commutingFlowAction {k m : ℕ}
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u}) :
    HessianConeStructureStatement.{u} E k m :=
  hessianConeStructure_of_children
    (hessianConeChart_of_children unitLinkManifold
      (radialTranslationFlow_of_children hG (radialFieldsCommute k)) coneFlowIsometry)
    (coneLinkEinstein k m) (coneMeasure k m)
    (coneLinkOrientation_of_children immersedThickeningOrientation splitStaticChartImmersion)

/-- **Headline: `hBoot` over its four open leaves.** `RF-30-arxiv-2.tex` lines 6029–6043, via
`coneChartsOfWorkingAssumptionThree_of_rowChildren` at `(k, m, Δ) = (1, 2, 3)`. -/
theorem coneChartsOfWorkingAssumptionThree_of_openLeaves
    (hcore : RowSliceChartCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hloc : RowSliceCoreLocalChartsStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hker : RowSlicePointKernelLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{u}) :
    ConeChartsOfWorkingAssumptionThreeStatement.{u} :=
  coneChartsOfWorkingAssumptionThree_of_rowChildren
    (rowMaximalStaticSlice_of_rowSliceLeaves hcore hloc hker) radialIdentities_proved
    rowProperShells_proved (hessianConeStructure_of_commutingFlowAction hG)

/-- The consumer instance `ConeChartsOfWorkingAssumptionThreeStatement.{0}` (`hBoot`). -/
theorem coneChartsOfWorkingAssumptionThree_zero_of_openLeaves
    (hcore : RowSliceChartCoreStatement.{0} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hloc : RowSliceCoreLocalChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hker : RowSlicePointKernelLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{0}) :
    ConeChartsOfWorkingAssumptionThreeStatement.{0} :=
  coneChartsOfWorkingAssumptionThree_of_openLeaves hcore hloc hker hG

end RicciFlow.Bamler.Structure
