/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Connected.Clopen

/-! # Transitivity from local orbit neighborhoods -/

open Set Filter
open scoped Topology
namespace MulAction
variable {G X : Type*} [Group G] [TopologicalSpace X] [PreconnectedSpace X]
  [MulAction G X]

/-- If each orbit contains a neighborhood of its base point, a group action
on a preconnected space is transitive. No continuity of the group parameter
is required. -/
theorem isPretransitive_of_orbit_mem_nhds
    (h : ∀ x : X, orbit G x ∈ 𝓝 x) : IsPretransitive G X := by
  have hopen (a : X) : IsOpen (orbit G a) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rw [← orbit_eq_iff.mpr hx]
    exact h x
  have hclosed (a : X) : IsClosed (orbit G a) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset (h x)
    intro y hy hya
    exact hx (mem_orbit_trans (mem_orbit_symm.mp hy) hya)
  constructor
  intro a b
  have hall : orbit G a = univ :=
    IsClopen.eq_univ ⟨hclosed a, hopen a⟩ ⟨a, mem_orbit_self a⟩
  have hb : b ∈ orbit G a := hall ▸ mem_univ b
  exact hb

end MulAction
