/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of a solution to a parameter-dependent linear equation from
invertibility at just the base parameter. -/

open Set Filter
open scoped Topology ContDiff

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An actual solution of a smoothly varying linear equation is smooth
near an invertible base operator. No regularity of the solution is assumed,
and the parameter set may have boundary. -/
theorem IsInvertible.contDiffWithinAt_solution
    {A : V → X →L[𝕜] Y} {b : V → Y} {u : V → X} {S : Set V} {p : V}
    {n : ℕ∞ω} (hAi : (A p).IsInvertible) (hA : ContDiffWithinAt 𝕜 n A S p)
    (hb : ContDiffWithinAt 𝕜 n b S p) (hp : p ∈ S)
    (heq : ∀ z ∈ S, A z (u z) = b z) : ContDiffWithinAt 𝕜 n u S p := by
  have hi := hAi.contDiffAt_map_inverse.comp_contDiffWithinAt p hA
  have hinv : ∀ᶠ z in 𝓝[S] p, (A z).IsInvertible :=
    hA.continuousWithinAt hAi.eventually_nhds
  apply (hi.clm_apply hb).congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [hinv, self_mem_nhdsWithin] with z hz hzs
  exact (hz.inverse_apply_eq.mpr (heq z hzs).symm).symm

end ContinuousLinearMap
