/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Keeping a logarithmic maximum on the regular locus

The deleted set does not belong to the domain. The pole tends to minus
infinity outside compact subsets of that domain.
-/

open Filter

namespace Real

/-- At fixed penalty the trace needs an upper bound only. No lower bound
away from zero near the deleted set is needed. -/
theorem exists_log_pole_max {X : Type*} [TopologicalSpace X] [Nonempty X]
    {S ψ : X → ℝ} {δ : ℝ} (hs : Continuous S) (pos : ∀ x, 0 < S x)
    (bd : BddAbove (Set.range S)) (hp : Continuous ψ)
    (pole : Tendsto ψ (cocompact X) atBot) (hd : 0 < δ) :
    ∃ y, ∀ x, log (S x) + δ * ψ x ≤ log (S y) + δ * ψ y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨M, hM⟩ := bd
  apply ((hs.log fun x => (pos x).ne').add (hp.const_mul δ)).exists_forall_ge' x₀
  filter_upwards [pole.eventually (eventually_le_atBot
    ((log (S x₀) + δ * ψ x₀ - log M) / δ))] with x hx
  have hx' := (le_div_iff₀ hd).mp hx
  have hm := log_le_log (pos x) (show S x ≤ M from hM (Set.mem_range_self x))
  change log (S x) + δ * ψ x ≤ log (S x₀) + δ * ψ x₀
  linarith

end Real
