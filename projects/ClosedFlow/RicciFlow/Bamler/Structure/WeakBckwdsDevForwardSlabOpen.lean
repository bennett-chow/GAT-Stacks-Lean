/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabAssembly
import RicciFlow.Bamler.Structure.WeakBckwdsDevFlatLimitChartsProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowFill
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowInitialGeometryClosed
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiSliceCapture

/-! # The forward slab (3A) over its four remaining open children

Bamler III, arXiv:2009.03243v2, proof of `Lem_weak_bckwds_pseudo`. Child 4
(`WeakBckwdsDevForwardSlabFinalWindowStatement`) is closed with no hypotheses from 4a-IG
(`weakBckwdsDevFinalWindowInitialGeometry`) and 4b (`weakBckwdsDevFinalWindowShi`). Child 2 is
the proved `weakBckwdsDevFlatLimitCharts`. `weakBckwdsDevForwardSlab_of_open` then states 3A
over `Thm1560KernelIdentityStatement`, b1, b2 and the band child; it is conditional on these
four. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4 (the final window)**, proved with no hypotheses. -/
theorem weakBckwdsDevForwardSlabFinalWindow :
    WeakBckwdsDevForwardSlabFinalWindowStatement.{u} E :=
  weakBckwdsDevForwardSlabFinalWindow_of_shi_initialGeometry
    weakBckwdsDevFinalWindowInitialGeometry weakBckwdsDevFinalWindowShi

/-- **The forward slab (3A) over its four open children** (children 2 and 4 filled). -/
theorem weakBckwdsDevForwardSlab_of_open
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hb1 : WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E)
    (hb2 : WeakBckwdsDevRadialBandInvariantStatement.{u} E)
    (hband : WeakBckwdsDevCaptureHitBandStatement.{u} E) :
    WeakBckwdsDevForwardSlabStatement.{u} E :=
  weakBckwdsDevForwardSlab_of_posQAlong2 weakBckwdsDevFlatLimitCharts
    weakBckwdsDevForwardSlabFinalWindow hK hb1 hb2 hband

end RicciFlow.Bamler.Structure
