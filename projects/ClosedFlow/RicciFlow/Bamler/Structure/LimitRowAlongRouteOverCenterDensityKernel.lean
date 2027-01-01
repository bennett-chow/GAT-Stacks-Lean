/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongRouteAssembly
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreTendsto
import RicciFlow.Bamler.Structure.LimitRowGlueCenterSliceMetric
import RicciFlow.Bamler.Structure.RowSliceGlueSliceTransitionClosed
import RicciFlow.Bamler.Structure.LimitRowGlueLocalAtlasTendsto
import RicciFlow.Bamler.Structure.LimitRowGlueLocalTendstoTransfer
import RicciFlow.Bamler.Structure.LimitRowGlueLocalJointMetricClosed
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityClosed
import RicciFlow.Bamler.Structure.LimitRowGlueLocalCloseProof
import RicciFlow.Bamler.Structure.LimitRowGlueLocalSeparatedProof
import RicciFlow.Bamler.Structure.LimitRowGlueCenterClosed
import RicciFlow.Bamler.Structure.LimitRowGlueCenterJointMetric
import RicciFlow.Bamler.Structure.LimitRowGlueCenterTimeVector
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsClosed
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureSubconvergeClosed
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalarClosed

/-!
# Theorem 9.31-along and the row-slice regular core over the last two centre transfers

Of the fourteen leaves of `limitRowSmoothConvergenceAlong_of_openLeaves`, twelve are proved.
The two remaining hypotheses are the centre density and kernel transfers
(`LimitRowGlueCenterDensityStatement`, `LimitRowGlueCenterKernelStatement`; Lane C). The same
two give `LimitRowGlueMapsCoreTendstoStatement`, hence `RowSliceRegularCoreStatement` via
`rowSliceRegularCore_of_coreTendsto'`.

This file is wiring only: it states nothing new and is closed outright once the two
transfers are proved.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 9.31-along over the centre density and kernel transfers.** -/
theorem limitRowSmoothConvergenceAlong_of_centerDensityKernel
    (hcdn : LimitRowGlueCenterDensityStatement.{u} E)
    (hcker : LimitRowGlueCenterKernelStatement.{u} E) :
    LimitRowSmoothConvergenceAlongStatement.{u} E :=
  limitRowSmoothConvergenceAlong_of_openLeaves (limitRowGlueLocalJointMetric E)
    (limitRowGlueLocalDensity E) limitRowGlueLocalClose limitRowGlueLocalSeparated
    limitRowGlueCenter limitRowGlueCenterJointMetric limitRowGlueCenterTimeVector hcdn hcker
    limitRowGlueRadiusFloorClosed limitRowGlueDensityFloorClosed limitRowSpacetimeWholeSequence
    limitRowAlongCaptureSubconverge (limitRowAlongCaptureScalar E)

/-- **The gluing core with point convergence over the centre density and kernel transfers.** -/
theorem limitRowGlueMapsCoreTendsto_of_centerDensityKernel
    (hcdn : LimitRowGlueCenterDensityStatement.{u} E)
    (hcker : LimitRowGlueCenterKernelStatement.{u} E) :
    LimitRowGlueMapsCoreTendstoStatement.{u} E :=
  limitRowGlueMapsCoreTendsto_of_children
    (limitRowGlueLocalAtlasTendsto_of_tendsto limitRowGlueLocalTendsto)
    (limitRowGlueLocalGlued_of_center limitRowGlueCenter limitRowGlueCenterJointMetric
      limitRowGlueCenterTimeVector hcdn hcker)

/-- **The row-slice regular core over the centre density and kernel transfers.** -/
theorem rowSliceRegularCore_of_centerDensityKernel {k Δ : ℕ}
    (hcdn : LimitRowGlueCenterDensityStatement.{u} E)
    (hcker : LimitRowGlueCenterKernelStatement.{u} E) :
    RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_coreTendsto'
    (limitRowGlueMapsCoreTendsto_of_centerDensityKernel hcdn hcker)

end RicciFlow.Bamler.Structure
