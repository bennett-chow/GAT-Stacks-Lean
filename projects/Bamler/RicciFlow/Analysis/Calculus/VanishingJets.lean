/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Vanishing jets at the boundary of an open zero set

Continuity of the actual iterated derivative propagates its vanishing from
an open zero set to boundary points where the function has enough regularity.
The order-zero case includes the value of the function itself.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every jet through the available order vanishes at a closure point of an
open set on which the function is zero. Only regularity at that point is needed. -/
theorem ContDiffAt.iteratedFDeriv_eq_zero_of_mem_closure
    {f : E → F} {s : Set E} {x : E} {n : ℕ∞ω} {k : ℕ}
    (hf : ContDiffAt ℝ n f x) (hs : IsOpen s) (hx : x ∈ closure s)
    (hz : EqOn f 0 s) (hk : (k : ℕ∞ω) ≤ n) :
    iteratedFDeriv ℝ k f x = 0 := by
  apply (hf.continuousAt_iteratedFDeriv hk).continuousWithinAt.eq_const_of_mem_closure hx
  intro y hy
  have heq : f =ᶠ[𝓝 y] 0 := Filter.mem_of_superset (hs.mem_nhds hy) hz
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (heq.iteratedFDeriv ℝ k).eq_of_nhds
