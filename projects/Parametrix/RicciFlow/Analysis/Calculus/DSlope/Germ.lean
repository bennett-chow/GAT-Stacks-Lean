/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.DSlope

/-! # Germ locality of the canonically filled divided difference -/

open Filter
open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The filled divided difference depends on the germ at its base and the
local germ at its argument. No differentiability assumption is needed. -/
theorem Filter.EventuallyEq.dslope {f g : 𝕜 → E} {a b : 𝕜}
    (ha : f =ᶠ[𝓝 a] g) (hb : f =ᶠ[𝓝 b] g) :
    dslope f a =ᶠ[𝓝 b] dslope g a := by
  filter_upwards [hb] with t ht
  by_cases h : t = a
  · subst t
    simpa only [dslope_same] using ha.deriv_eq
  · rw [dslope_of_ne _ h, dslope_of_ne _ h]
    simp only [slope, ht, ha.eq_of_nhds]
