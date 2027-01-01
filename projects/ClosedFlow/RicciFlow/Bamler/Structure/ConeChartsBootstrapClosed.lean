/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeChartsBootstrapFourProof
import RicciFlow.Bamler.Structure.RowSliceChartCoreProof
import RicciFlow.Bamler.Structure.RowSliceGoodLimitRegularProof
import RicciFlow.Bamler.Structure.RowSliceGenCharts
import RicciFlow.Bamler.Structure.RowSliceGenChartsClosed
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Analysis.Manifold.FlowPreservesFieldProof

/-!
# The cone-chart bootstrap step (`hBoot`), closed

`ConeChartsOfWorkingAssumptionThreeStatement` (frozen in `Cor172Chain`; the `Δ = 3`
cone-chart step, which by its definition lives in dimension `4`) holds with no hypotheses:
`coneChartsOfWorkingAssumptionThree_of_openLeaves` applied to
* `hcore`: `rowSliceChartCore_one_three rowSliceGoodLimitRegular_one_three rowSliceRegularCore`;
* `hloc`: `rowSliceCoreLocalChartsGen'` at `n = 4`;
* `hker`: `rowSlicePointKernelLimitGen'` at `n = 4`;
* `hG`: `FlowPreservesFieldProof.commutingFlowAction`.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **`hBoot`**, the cone charts under Working Assumption 3, with no hypotheses. -/
theorem coneChartsOfWorkingAssumptionThree_closed :
    ConeChartsOfWorkingAssumptionThreeStatement.{u} :=
  coneChartsOfWorkingAssumptionThree_of_openLeaves
    (rowSliceChartCore_one_three rowSliceGoodLimitRegular_one_three rowSliceRegularCore)
    (rowSliceCoreLocalChartsStatementGen'_four.mp rowSliceCoreLocalChartsGen')
    (rowSlicePointKernelLimitStatementGen'_four.mp rowSlicePointKernelLimitGen')
    RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction

/-- The consumer instance at universe `0`. -/
theorem coneChartsOfWorkingAssumptionThree_closed₀ :
    ConeChartsOfWorkingAssumptionThreeStatement.{0} :=
  coneChartsOfWorkingAssumptionThree_closed

end RicciFlow.Bamler.Structure
