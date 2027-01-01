/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Covering.Fiber.FiniteCardinality
import DifferentialGeometry.Topology.Manifold.Paths

/-! # Positive finite sheet numbers of genuine compact covers -/

open Set
open scoped ENNReal

namespace DifferentialGeometry.Topology.Covering

/-- A genuine compact cover of a path-connected base has a positive constant
sheet count when its projection is surjective. -/
theorem exists_positive_encard_fiber_eq_natCast {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T1Space Y]
    [PathConnectedSpace Y] (p : X → Y) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) :
    ∃ k : ℕ, 0 < k ∧ ∀ y, {x : X | p x = y}.encard = (k : ℕ∞) := by
  obtain ⟨k, hk⟩ :=
    DifferentialGeometry.Topology.Covering.exists_encard_fiber_eq_natCast_of_compact hp
  have hY : Nonempty Y := inferInstance
  obtain ⟨y⟩ := hY
  obtain ⟨x, hx⟩ := hsurj y
  have hpos : 0 < ({z : X | p z = y} : Set X).encard :=
    Set.encard_pos.mpr ⟨x, hx⟩
  rw [hk] at hpos
  exact ⟨k, by exact_mod_cast hpos, hk⟩

/-- A compact cover of a connected manifold has a positive constant actual fiber count. -/
theorem exists_positive_encard_fiber_eq_natCast_of_connected_manifold
    {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [ChartedSpace E Y]
    [T1Space Y] [ConnectedSpace Y] (p : X → Y) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) :
    ∃ k : ℕ, 0 < k ∧ ∀ y, {x : X | p x = y}.encard = (k : ℕ∞) := by
  let : PathConnectedSpace Y :=
    DifferentialGeometry.Topology.Manifold.pathConnectedSpace_of_connected (E := E)
  exact exists_positive_encard_fiber_eq_natCast p hp hsurj

end DifferentialGeometry.Topology.Covering
