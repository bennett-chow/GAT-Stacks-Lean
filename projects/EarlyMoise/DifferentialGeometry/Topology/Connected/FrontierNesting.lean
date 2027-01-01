import DifferentialGeometry.Topology.Connected.Frontier

open Set

namespace DifferentialGeometry.Topology

theorem disjoint_or_eq_of_isPreconnected_of_disjoint_frontier
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V)
    (hcU : IsPreconnected U) (hcV : IsPreconnected V)
    (hUV : Disjoint U (frontier V)) (hVU : Disjoint V (frontier U)) :
    Disjoint U V ∨ U = V := by
  by_cases hdisj : Disjoint U V
  · exact Or.inl hdisj
  right
  have hmeet : (U ∩ V).Nonempty := not_disjoint_iff_nonempty_inter.mp hdisj
  have hsubUV : U ⊆ V := by
    simpa only [hV.interior_eq] using
      subset_interior_of_isPreconnected_of_disjoint_frontier hcU hUV
        (hV.interior_eq.symm ▸ hmeet)
  have hsubVU : V ⊆ U := by
    apply interior_subset.trans' ?_
    apply subset_interior_of_isPreconnected_of_disjoint_frontier hcV hVU
    simpa only [hU.interior_eq, inter_comm] using hmeet
  exact subset_antisymm hsubUV hsubVU

theorem disjoint_interior_or_eq_of_closure_interior_eq
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : closure (interior A) = A) (hB : closure (interior B) = B)
    (hcA : IsPreconnected (interior A)) (hcB : IsPreconnected (interior B))
    (hAB : Disjoint (interior A) (frontier B))
    (hBA : Disjoint (interior B) (frontier A)) :
    Disjoint (interior A) (interior B) ∨ A = B := by
  rcases disjoint_or_eq_of_isPreconnected_of_disjoint_frontier
    isOpen_interior isOpen_interior hcA hcB
    (hAB.mono_right frontier_interior_subset) (hBA.mono_right frontier_interior_subset) with
    hdisj | heq
  · exact Or.inl hdisj
  · exact Or.inr (hA.symm.trans ((congrArg closure heq).trans hB))

theorem disjoint_interior_of_frontier_ne_of_closure_interior_eq
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : closure (interior A) = A) (hB : closure (interior B) = B)
    (hcA : IsPreconnected (interior A)) (hcB : IsPreconnected (interior B))
    (hAB : Disjoint (interior A) (frontier B))
    (hBA : Disjoint (interior B) (frontier A))
    (hne : frontier A ≠ frontier B) : Disjoint (interior A) (interior B) := by
  exact (disjoint_interior_or_eq_of_closure_interior_eq hA hB hcA hcB hAB hBA).resolve_right
    (fun heq ↦ hne (congrArg frontier heq))

end DifferentialGeometry.Topology
