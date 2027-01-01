/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop161Proved
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoGenAlong

/-! # `CanonicalSplittingRegularity n 2` (Corollary 16.2 in the canonical model), proved

Bamler III, arXiv:2009.03243v2, Corollary 16.2 (`Cor_working_ass_Delta_2`). The composition
`canonicalSplittingRegularityTwoGen_of_coneLim` (`CanonicalSplittingRegularityTwoGenAlong.lean`)
rests on `hConeLimG` alone, which is proved hypothesis-free (`codimTwoConeSliceLimitGen`,
`Prop161Proved.lean`). Named here for the `Δ = 2` consumers of Theorem 15.50 (v)
(`Thm1550CompletenessTwoChildren.lean`) and Theorem 15.28 at `Δ = 2`.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **`CanonicalSplittingRegularity n 2`, every `n`, with no hypotheses.** -/
theorem canonicalSplittingRegularity_two_proved (n : ℕ) : CanonicalSplittingRegularity.{u} n 2 :=
  canonicalSplittingRegularityTwoGen_of_coneLim codimTwoConeSliceLimitGen

end RicciFlow.Bamler.Structure
