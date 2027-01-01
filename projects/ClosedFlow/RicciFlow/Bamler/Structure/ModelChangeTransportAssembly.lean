/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAEIsometryStatement

/-! # The original-to-bad-row transport step, unconditionally

`originalToBadRowTransport_of_correspondence` reduces `OriginalToBadRowTransportStatement` to
the almost-everywhere isometry transport of correspondences, which
`correspondenceAEIsometryTransportStatement` proves. Together they give the transport step with
no remaining hypotheses.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The transport step from original sequences to bad-row slab limits.** -/
theorem originalToBadRowTransport {n : ℕ} [NeZero n] :
    OriginalToBadRowTransportStatement.{u} E n :=
  originalToBadRowTransport_of_correspondence correspondenceAEIsometryTransportStatement

end RicciFlow.Bamler.Structure
