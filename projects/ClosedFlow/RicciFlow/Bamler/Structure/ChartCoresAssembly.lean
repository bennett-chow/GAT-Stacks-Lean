/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EuclideanMoserBound
import RicciFlow.Analysis.Heat.ChartCurvatureFormulas
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBoundConjugateLocal
import RicciFlow.Bamler.Structure.AlmostConeSliceDefectTransfer
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier

/-! # The chart cores, assembled

The two parabolic interior chart cores are now unconditional:

* `parabolicInteriorChartBound`: the heat-equation core, from the Euclidean interior estimate
  (`euclideanParabolicInterior`), the chart Laplacian formula and the chart volume bound;
* `parabolicInteriorChartBoundConjugate`: the original frozen conjugate core, with the local
  chart scalar smoothness `chartScalarUniformlySmoothLocal` (proved in
  `ChartCurvatureFormulas.lean`).

The Shi-type chart metric bound is open only in the two children of Hamilton's coordinate
lemma (`HamiltonChartSpatialStatement`, `CoordinateFlowJointBoundStatement`). Consequently
Theorem 15.50 (slice form, `Thm_limit_from_strong_splitting`, Bamler III TeX l.5331) and the
almost-cone slice of §16 are open only in those two children (and, for the latter, the slice
equicontinuity child). Composition only.
-/

set_option autoImplicit false
universe u uE

namespace RicciFlow.Bamler.Structure

open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.ChartCurvature

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The heat-equation chart core, proved.** -/
theorem parabolicInteriorChartBound : ParabolicInteriorChartBoundStatement.{u} E :=
  parabolicInteriorChartBound_of_children E euclideanParabolicInterior sliceChartLaplacianFormula
    (chartVolumeLower E)

variable (E) in
/-- **The conjugate chart core (original frozen statement), proved.** -/
theorem parabolicInteriorChartBoundConjugate :
    ParabolicInteriorChartBoundConjugateStatement.{u} E :=
  parabolicInteriorChartBoundConjugate_of_children' E euclideanParabolicInterior
    sliceChartLaplacianFormula (chartVolumeLower E) (chartScalarUniformlySmoothLocal E)

variable (E) in
/-- **The Shi-type chart metric bound, over Hamilton's two children.** -/
theorem ricciFlowChartMetricFamilyBound_of_hamilton
    (hsp : HamiltonChartSpatialStatement.{u} E) (hjoint : CoordinateFlowJointBoundStatement) :
    RicciFlowChartMetricFamilyBoundStatement.{u} E :=
  ricciFlowChartMetricFamilyBound_of_tensor E (hamiltonChartMetricTensor_of_children E hsp hjoint)

/-- **Theorem 15.50 (slice form), open only in Hamilton's two children.** -/
theorem limitFromStrongSplitting_hamilton [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (h2 : 2 ≤ Module.finrank ℝ E) (hsp : HamiltonChartSpatialStatement.{u} E)
    (hjoint : CoordinateFlowJointBoundStatement) :
    LimitFromStrongSplittingStatement.{u} E k :=
  limitFromStrongSplitting_frontier h2 euclideanParabolicInterior
    (hamiltonChartMetricTensor_of_children E hsp hjoint)

/-- **The almost-cone slice, open only in Hamilton's two children and the slice
equicontinuity child.** -/
theorem codimTwoAlmostConeSlice_of_hamilton {n : ℕ}
    (hsp : HamiltonChartSpatialStatement.{u} E) (hjoint : CoordinateFlowJointBoundStatement)
    (hC : AlmostConeSliceDefectSliceEquicontinuityStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoAlmostConeSliceStatement.{u} E n :=
  codimTwoAlmostConeSlice_of_cores' (parabolicInteriorChartBound E)
    (parabolicInteriorChartBoundConjugate E)
    (ricciFlowChartMetricFamilyBound_of_hamilton E hsp hjoint) hC

end RicciFlow.Bamler.Structure
