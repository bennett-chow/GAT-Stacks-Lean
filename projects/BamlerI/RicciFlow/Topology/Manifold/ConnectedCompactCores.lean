/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.ConnectedExhaustion

/-! # One sequence of connected compact cores containing a fixed point -/

open Set
namespace RicciFlow.Topology.Manifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SigmaCompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- Connected compact cores can be chosen monotonically, all containing the same
point, and every compact set lies in their interiors eventually. -/
theorem exists_connected_compact_core_exhaustion (p : X) :
    ∃ K : ℕ → Set X, Monotone K ∧
      (∀ n, IsCompact (K n) ∧ IsConnected (K n) ∧ p ∈ K n) ∧
      ∀ L : Set X, IsCompact L → ∃ k, ∀ n, k ≤ n → L ⊆ interior (K n) := by
  classical
  obtain ⟨U, hU, hcompact, hconn, hp⟩ :=
    (default : CompactExhaustion X).exists_connected_open_exhaustion p
  refine ⟨fun n => closure (U n), fun _ _ h => closure_mono (hU.monotone h),
    fun n => ⟨hcompact n, (hconn n).closure, subset_closure (hp n)⟩, ?_⟩
  intro L hL
  obtain ⟨k, hk⟩ := hU.subset L hL
  exact ⟨k, fun n hn => (hk n hn).trans (hU.isOpen n).subset_interior_closure⟩
end RicciFlow.Topology.Manifold
