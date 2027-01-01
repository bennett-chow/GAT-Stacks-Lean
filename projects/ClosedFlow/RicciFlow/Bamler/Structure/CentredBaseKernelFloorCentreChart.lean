/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorAssembled
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceApproxProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartLocalCaptureProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentification

/-! # The centred base-kernel floor over Lane A's centre chart alone

`centredBaseKernelFloor_of_centreChart` closes `CentredBaseKernelFloorStatement E` (Bamler III
arXiv:2009.03243v2, lines 7123–7131) over the single binder `CentredLimitCentreChartStatement E`
(Lane A; a binder of the proved (α) step), filling Lane B's last two children with the proved
`centredBaseKernelChartSliceApprox` and `centredBaseKernelChartLocalCapture`.
`centredLimitPastSplitting_of_centreChart` gives Lane A's `CentredLimitPastSplittingStatement E`
over the same binder.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The centred base-kernel floor over Lane A's centre chart.** -/
theorem centredBaseKernelFloor_of_centreChart
    (hchart : CentredLimitCentreChartStatement.{u} E) :
    CentredBaseKernelFloorStatement.{u} E :=
  centredBaseKernelFloor_of_open hchart
    (centredBaseKernelChartSliceIdentification_of_approx centredBaseKernelChartSliceApprox)
    centredBaseKernelChartLocalCapture

/-- **`CentredLimitPastSplittingStatement` over Lane A's centre chart.** -/
theorem centredLimitPastSplitting_of_centreChart
    (hchart : CentredLimitCentreChartStatement.{u} E) :
    CentredLimitPastSplittingStatement.{u} E :=
  centredLimitPastSplitting_of_kernelFloor (centredBaseKernelFloor_of_centreChart hchart)

end RicciFlow.Bamler.Structure
