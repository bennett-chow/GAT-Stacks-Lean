/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.MetricFlowRescaleFutureContinuousCore
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimit

/-! # The rescaling child of the shifted limit pair

Proves the child `MetricFlowRescaleFutureContinuousStatement`
(`NoncollapsedRFLimitShiftLimit.lean`) from
`Bamler.MetricFlow.IsFutureContinuous.parabolicRescale`
(`MetricFlowRescaleFutureContinuousCore.lean`).
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Parabolic rescalings keep future continuity** (Bamler II, Definition 4.7 and
Lemma 3.4 / Remark 3.22). -/
theorem metricFlowRescaleFutureContinuous : MetricFlowRescaleFutureContinuousStatement :=
  fun {_} _ c _ t₀ hF => _root_.Bamler.MetricFlow.IsFutureContinuous.parabolicRescale c t₀ hF

end RicciFlow.Bamler.Structure
