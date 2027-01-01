/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureRoute
import RicciFlow.Bamler.Structure.LimitRowSpacetimeSlice
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMass
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.LimitRowGlueAlongDim
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.Structure.LimitRowGlueCore
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothSlice
import RicciFlow.Bamler.Structure.LimitRowGlueJointSmooth
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetric
import RicciFlow.Bamler.Structure.LimitRowGlueJointTime
import RicciFlow.Bamler.Structure.LimitRowGlueKernelLocalClosed
import RicciFlow.Bamler.Structure.LimitRowGlueCenterSliceMetric
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.LimitRowGlueCoreLocal

/-! # Theorem 9.31 along the rows over its open leaves

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
journal 9.21) and Definition 9.30; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`.

Two closed assemblies of the frozen `LimitRowSmoothConvergenceAlongStatement E`
(`RegularPartAlong.lean`), with clause (C) taken from `limitRowAlongCapture_of_children`
(`LimitRowAlongCaptureRoute.lean`):

* `limitRowSmoothConvergenceAlong_of_glue_capChildren`: over the glue
  (`LimitRowSpacetimeGlueAlongStatement`), the whole-sequence principle
  (`LimitRowSpacetimeWholeSequenceStatement`) and the two capture children;
* `limitRowSmoothConvergenceAlong_of_openLeaves`: over exactly the leaves of the glue tree that
  have no proof in the repository, the whole-sequence principle and the two capture children.
  The proved inputs are the slice and joint smoothness, the slice metric, the time vector, the
  local kernel, the centre slice metric, the dimension, the topology of `ℛ*`, the density
  convergence and the mass capture.

No hypothesis is an `ℛ ⊆ ℛ*` statement for every subsequence, Theorem 2.14 or a
`NoncollapsedRFLimit*` result.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 9.31 along the rows over the glue, the whole-sequence principle and the two
capture children.** -/
theorem limitRowSmoothConvergenceAlong_of_glue_capChildren
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} E)
    (hsub : LimitRowAlongCaptureSubconvergeStatement.{u} E)
    (hsc : LimitRowAlongCaptureScalarStatement.{u} E) :
    LimitRowSmoothConvergenceAlongStatement.{u} E :=
  limitRowSmoothConvergenceAlong_of_children
    (limitRowSliceAlong_of_spacetime (limitRowSpacetimeAlong_of_children hG hW)
      limitRowSpacetimeMassCapture)
    (limitRowAlongCapture_of_children hsub hsc)

/-- **Theorem 9.31 along the rows over its open leaves**: four chartwise atlas children
(joint metric, density, closeness on overlaps, separation), the centre-of-mass construction and
its four transfers other than the proved slice metric, the radius and kernel floors of the glued
maps, the whole-sequence principle and the two capture children. -/
theorem limitRowSmoothConvergenceAlong_of_openLeaves
    (hjm : LimitRowGlueLocalJointMetricStatement.{u} E)
    (hdn : LimitRowGlueLocalDensityStatement.{u} E)
    (hcl : LimitRowGlueLocalCloseStatement.{u} E)
    (hsp : LimitRowGlueLocalSeparatedStatement.{u} E)
    (hcen : LimitRowGlueCenterStatement.{u} E)
    (hcjm : LimitRowGlueCenterJointMetricStatement.{u} E)
    (hctv : LimitRowGlueCenterTimeVectorStatement.{u} E)
    (hcdn : LimitRowGlueCenterDensityStatement.{u} E)
    (hcker : LimitRowGlueCenterKernelStatement.{u} E)
    (hrad : LimitRowGlueRadiusFloorStatement.{u} E)
    (hfloor : LimitRowGlueDensityFloorStatement.{u} E)
    (hW : LimitRowSpacetimeWholeSequenceStatement.{u} E)
    (hsub : LimitRowAlongCaptureSubconvergeStatement.{u} E)
    (hsc : LimitRowAlongCaptureScalarStatement.{u} E) :
    LimitRowSmoothConvergenceAlongStatement.{u} E :=
  limitRowSmoothConvergenceAlong_of_glue_capChildren
    (limitRowSpacetimeGlueAlong_of_maps
      (limitRowSpacetimeGlueMaps_of_core
        (limitRowGlueMapsCore_of_eventual
          (limitRowGlueEventual_of_children
            (limitRowGlueLocalAtlas_of_children limitRowGlueLocalSliceSmooth
              limitRowGlueLocalJointSmooth limitRowGlueLocalSliceMetric hjm
              limitRowGlueLocalTimeVector hdn limitRowGlueLocalKernel hcl hsp)
            (limitRowGlueAssembly_of_children
              (limitRowGlueLocalGlued_of_center hcen hcjm hctv hcdn hcker))))
        hrad hfloor))
    hW hsub hsc

end RicciFlow.Bamler.Structure
