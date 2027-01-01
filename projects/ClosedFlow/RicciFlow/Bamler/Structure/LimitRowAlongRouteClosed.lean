/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongRouteOverCenterDensityKernel
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreTendstoBridge
import RicciFlow.Bamler.Structure.LimitRowGlueCenterDensityProof
import RicciFlow.Bamler.Structure.LimitRowGlueCenterKernelProof
import RicciFlow.Bamler.Structure.RegularPartAlong
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-!
# Theorem 9.31-along, its gluing and capture inputs, and the row-slice regular core, closed

With Lane C's centre density and kernel transfers (`limitRowGlueCenterDensity`,
`limitRowGlueCenterKernel`) all fourteen leaves of 9.31-along are proved, so the following
hold with no hypotheses:
* `limitRowGlueLocalGlued` and `limitRowGlueMapsCoreTendsto` (and its import-clean primed
  form `limitRowGlueMapsCoreTendsto'`, the input `hcore` of the general-`n` chart core);
* `limitRowSpacetimeGlueAlong` (`hG`) and `limitRowAlongCapture` (`hCap`);
* `limitRowSmoothConvergenceAlong` (the consumer-tailored fragment of Paper II, Theorem 9.31
  along the row; see `LimitRowSmoothConvergenceAlongStatement`);
* `regularPartCompactCapture` (Theorem 9.31 with `ℛ* = ℛ`, via `limitRowRegularStar`);
* `rowSliceRegularCore`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Centre-of-mass gluing of the local atlas**, with no hypotheses. -/
theorem limitRowGlueLocalGlued : LimitRowGlueLocalGluedStatement.{u} E :=
  limitRowGlueLocalGlued_of_center limitRowGlueCenter limitRowGlueCenterJointMetric
    limitRowGlueCenterTimeVector limitRowGlueCenterDensity limitRowGlueCenterKernel

/-- **The gluing core with point convergence**, with no hypotheses. -/
theorem limitRowGlueMapsCoreTendsto : LimitRowGlueMapsCoreTendstoStatement.{u} E :=
  limitRowGlueMapsCoreTendsto_of_centerDensityKernel limitRowGlueCenterDensity
    limitRowGlueCenterKernel

/-- **The import-clean gluing core** (`hcore`), with no hypotheses. -/
theorem limitRowGlueMapsCoreTendsto' : LimitRowGlueMapsCoreTendstoStatement'.{u} E :=
  limitRowGlueMapsCoreTendsto'_of_unprimed limitRowGlueMapsCoreTendsto

/-- **Gluing along the row** (`hG`), with no hypotheses. -/
theorem limitRowSpacetimeGlueAlong : LimitRowSpacetimeGlueAlongStatement.{u} E :=
  limitRowSpacetimeGlueAlong_of_maps
    (limitRowSpacetimeGlueMaps_of_core
      (limitRowGlueMapsCore_of_eventual
        (limitRowGlueEventual_of_children
          (limitRowGlueLocalAtlas_of_children limitRowGlueLocalSliceSmooth
            limitRowGlueLocalJointSmooth limitRowGlueLocalSliceMetric
            (limitRowGlueLocalJointMetric E) limitRowGlueLocalTimeVector
            (limitRowGlueLocalDensity E) limitRowGlueLocalKernel limitRowGlueLocalClose
            limitRowGlueLocalSeparated)
          (limitRowGlueAssembly_of_children limitRowGlueLocalGlued)))
      limitRowGlueRadiusFloorClosed limitRowGlueDensityFloorClosed)

/-- **Capture along the row** (`hCap`), with no hypotheses. -/
theorem limitRowAlongCapture : LimitRowAlongCaptureStatement.{u} E :=
  limitRowAlongCapture_of_children limitRowAlongCaptureSubconverge
    (limitRowAlongCaptureScalar E)

/-- **9.31-along** (a fragment of Paper II, Theorem 9.31 along the row), no hypotheses. -/
theorem limitRowSmoothConvergenceAlong : LimitRowSmoothConvergenceAlongStatement.{u} E :=
  limitRowSmoothConvergenceAlong_of_centerDensityKernel limitRowGlueCenterDensity
    limitRowGlueCenterKernel

/-- **Compact capture on the regular part** (Theorem 9.31 with `ℛ* = ℛ`), no hypotheses. -/
theorem regularPartCompactCapture {n : ℕ} : RegularPartCompactCaptureStatement.{u} E n :=
  regularPartCompactCapture_of_along limitRowSmoothConvergenceAlong (limitRowRegularStar E)

/-- **The row-slice regular core**, with no hypotheses. -/
theorem rowSliceRegularCore {k Δ : ℕ} : RowSliceRegularCoreStatement.{u} E k Δ :=
  rowSliceRegularCore_of_centerDensityKernel limitRowGlueCenterDensity limitRowGlueCenterKernel

end RicciFlow.Bamler.Structure
