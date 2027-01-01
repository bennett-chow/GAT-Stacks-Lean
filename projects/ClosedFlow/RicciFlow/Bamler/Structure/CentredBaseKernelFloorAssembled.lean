/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorLimit
import RicciFlow.Bamler.Structure.CentredBaseKernelLimitConvergenceChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartIdentificationChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.Structure.CentredBaseKernelTimeEquicontinuityClosed
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren
import RicciFlow.Bamler.Structure.CentredLimitBaseKernelPositive
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved

/-! # The centred base-kernel floor over its remaining open children

`centredBaseKernelFloor_of_open` closes `CentredBaseKernelFloorStatement E` (Bamler III
arXiv:2009.03243v2, lines 7123–7131) over three open children, filling every other node of the
limit-level route `centredBaseKernelFloor_of_limitChildren`:

* (BP) placeholder: `centredRepointedKernelPointLimit_of_density repointedKernelDensityPointLimit`
  (Lane B, proved);
* (β-t) time equicontinuity: `centredBaseKernelTimeEquicontinuity` (Lane C, proved);
* (γ) positivity: `centredLimitBaseKernelPositive` (Lane B, proved);
* (β-i)(b) time shift: `centredBaseKernelChartTimeShift_of_localCapture` (Lane B, over local
  capture).

The open children are Lane A's centre chart `CentredLimitCentreChartStatement` (a binder of
(α)), and Lane B's slice identification (a) `CentredBaseKernelChartSliceIdentificationStatement`
and local capture `CentredBaseKernelChartLocalCaptureStatement`.
`centredLimitPastSplitting_of_open` then gives Lane A's `CentredLimitPastSplittingStatement E`
over the same three children.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The centred base-kernel floor over its three open children.** -/
theorem centredBaseKernelFloor_of_open
    (hchart : CentredLimitCentreChartStatement.{u} E)
    (ha : CentredBaseKernelChartSliceIdentificationStatement.{u} E)
    (hcap : CentredBaseKernelChartLocalCaptureStatement.{u} E) :
    CentredBaseKernelFloorStatement.{u} E :=
  centredBaseKernelFloor_of_limitChildren hchart
    (centredRepointedKernelPointLimit_of_density repointedKernelDensityPointLimit)
    (centredBaseKernelLimitConvergence_of_children
      (centredBaseKernelChartIdentification_of_children ha
        (centredBaseKernelChartTimeShift_of_localCapture hcap))
      centredBaseKernelTimeEquicontinuity)
    centredLimitBaseKernelPositive

/-- **`CentredLimitPastSplittingStatement` over the same three open children.** -/
theorem centredLimitPastSplitting_of_open
    (hchart : CentredLimitCentreChartStatement.{u} E)
    (ha : CentredBaseKernelChartSliceIdentificationStatement.{u} E)
    (hcap : CentredBaseKernelChartLocalCaptureStatement.{u} E) :
    CentredLimitPastSplittingStatement.{u} E :=
  centredLimitPastSplitting_of_kernelFloor (centredBaseKernelFloor_of_open hchart ha hcap)

end RicciFlow.Bamler.Structure
