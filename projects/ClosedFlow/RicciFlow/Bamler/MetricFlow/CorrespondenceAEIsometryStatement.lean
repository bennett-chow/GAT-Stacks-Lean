/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAEIsometry
import RicciFlow.Bamler.Structure.ModelChangeTransport

/-! # The almost-everywhere isometry transport child of the model change

Proof of `RicciFlow.Bamler.Structure.CorrespondenceAEIsometryTransportStatement` (item 3 of
`Structure/ModelChangeTransport.lean`): the new correspondence is
`C.transportAEFlowIsometry e`, and for every window its `𝔽`-distances with empty retained set
are bounded by those of `C` (`fDistanceWithin_restrictTime_transportAEFlowIsometry_le`), so
convergence to zero passes to it.
-/

set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

universe u

namespace RicciFlow.Bamler.Structure

/-- **Item 3 of the model change.** Almost-everywhere flow isometries carry a correspondence,
together with the convergence of compatible conjugate heat flows on every compact window. -/
theorem correspondenceAEIsometryTransportStatement :
    CorrespondenceAEIsometryTransportStatement.{u} := by
  intro I S F G A C A' hA e μ ν hcompat
  subst hA
  refine ⟨C.transportAEFlowIsometry e, fun a b _ h => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun k => ?_
  exact Bamler.MetricFlow.Correspondence.fDistanceWithin_restrictTime_transportAEFlowIsometry_le
    C e _ (some k) none (μ (some k)) (μ none) (ν (some k)) (ν none) (hcompat _) (hcompat _)

end RicciFlow.Bamler.Structure
