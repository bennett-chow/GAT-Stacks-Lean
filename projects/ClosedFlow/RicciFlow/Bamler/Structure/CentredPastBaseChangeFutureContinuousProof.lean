/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportChildren
import RicciFlow.Bamler.Structure.MetricFlowRescaleFutureContinuousCore
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict

/-!
# Child 3 of (a′): the base pair is future continuous

The base pair `BasePast.pair R x hR` is the support pair of a conjugate heat kernel on `R`
shifted by `-t(x)` and restricted to `(-∞, 0]`. Future continuity survives the parabolic shift
(`IsFutureContinuous.parabolicRescale`), the time restriction
(`IsFutureContinuousAt.restrict`) and the restriction to carried closed slices
(`IsFutureContinuousAt.restrictCarriedSlices`).
-/

set_option autoImplicit false
noncomputable section
open Set Bamler Bamler.MetricFlow
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child 3 of (a′)**: the base pair of a future continuous pair is future continuous. -/
theorem basePastFutureContinuous : BasePastFutureContinuousStatement.{u} := by
  intro R x hR hfc t
  exact IsFutureContinuousAt.restrictCarriedSlices _
    (fun s => ((BasePast.kernel R x hR).probability s :
      MeasureTheory.Measure ((BasePast.flow R x hR).Slice s)).support)
    (fun _ => MeasureTheory.Measure.isClosed_support)
    (fun s t' hst y => (BasePast.kernel R x hR).ae_mem_support_of_lt s t' hst y.val) t
    (IsFutureContinuousAt.restrict _ (BasePast.iic_subset R x hR) t
      ((hfc.parabolicRescale (c := 1) (t₀ := -(x.time : ℝ))) _))

end RicciFlow.Bamler.Structure
