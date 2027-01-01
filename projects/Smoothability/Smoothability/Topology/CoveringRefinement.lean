/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.CoveringLocalSections
public import Smoothability.Topology.FiniteCoverLocalData
/-! # Constructing continuous covering lifts after refining actual transition domains. -/
public section
noncomputable section
open Set TopologicalSpace
namespace Smoothability

/-- After a basis refinement of a finite cover, every specified continuous map on
an original double overlap lifts through the original surjective covering map.
The refinement does not require its double overlaps to be simply connected. -/
theorem exists_basis_refinement_covering_lifts_of_finite
    {X ι E Y : Type*} [TopologicalSpace X] [NormalSpace X] [Finite ι]
    [TopologicalSpace E] [TopologicalSpace Y]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
    (Q : Opens X → Prop)
    (hQ : ∀ (x : X) (O : Opens X), x ∈ O → ∃ W : Opens X, x ∈ W ∧ W ≤ O ∧ Q W)
    (f : E → Y) (hf : IsCoveringMap f) (hs : Function.Surjective f)
    (g : ∀ i j, C((U i ⊓ U j : Opens X), Y)) :
    ∃ (W : X → Opens X) (r : X → ι), (∀ x, x ∈ W x) ∧
      ∃ hWU : ∀ x, W x ≤ U (r x), (∀ x, Q (W x)) ∧
        ∀ x y, ∃ l : C((W x ⊓ W y : Opens X), E), ∀ w : (W x ⊓ W y : Opens X),
          f (l w) = g (r x) (r y) ⟨w.val, hWU x w.property.1, hWU y w.property.2⟩ := by
  classical
  let P (i j : ι) (O : Opens X) : Prop :=
    ∃ hOU : O ≤ U i ⊓ U j, ∃ l : C(O, E), ∀ w : O,
      f (l w) = g i j ⟨w.val, hOU w.property⟩
  have hP (i j : ι) (O V : Opens X) (hOV : O ≤ V) (hPV : P i j V) : P i j O := by
    obtain ⟨hVU, l, hl⟩ := hPV
    let q : C(O, V) := ⟨fun w => ⟨w.val, hOV w.property⟩, by fun_prop⟩
    exact ⟨hOV.trans hVU, l.comp q, fun w => hl (q w)⟩
  have hloc (i j : ι) (x : X) (hx : x ∈ U i ⊓ U j) :
      ∃ O : Opens X, x ∈ O ∧ P i j O := by
    exact exists_covering_local_lift_on_open f hf hs (U i ⊓ U j) (g i j) x hx
  obtain ⟨W, r, hxW, hWU, hWQ, hWP⟩ :=
    exists_basis_refinement_with_pair_data U hU Q hQ P hP hloc
  refine ⟨W, r, hxW, hWU, hWQ, fun x y => ?_⟩
  by_cases hne : ((W x : Set X) ∩ W y).Nonempty
  · obtain ⟨hOU, l, hl⟩ := hWP x y hne
    exact ⟨l, hl⟩
  · exact ⟨⟨fun w => (hne ⟨w.val, w.property⟩).elim,
      continuous_iff_continuousAt.mpr (fun w => (hne ⟨w.val, w.property⟩).elim)⟩,
        fun w => (hne ⟨w.val, w.property⟩).elim⟩

/-- Compactness reduces an arbitrary open cover to the finite refinement theorem.
The lifted functions are restrictions of the specified original overlap maps. -/
theorem exists_basis_refinement_covering_lifts_of_compact
    {X ι E Y : Type*} [TopologicalSpace X] [NormalSpace X] [CompactSpace X]
    [TopologicalSpace E] [TopologicalSpace Y]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
    (Q : Opens X → Prop)
    (hQ : ∀ (x : X) (O : Opens X), x ∈ O → ∃ W : Opens X, x ∈ W ∧ W ≤ O ∧ Q W)
    (f : E → Y) (hf : IsCoveringMap f) (hs : Function.Surjective f)
    (g : ∀ i j, C((U i ⊓ U j : Opens X), Y)) :
    ∃ (W : X → Opens X) (r : X → ι), (∀ x, x ∈ W x) ∧
      ∃ hWU : ∀ x, W x ≤ U (r x), (∀ x, Q (W x)) ∧
        ∀ x y, ∃ l : C((W x ⊓ W y : Opens X), E), ∀ w : (W x ⊓ W y : Opens X),
          f (l w) = g (r x) (r y) ⟨w.val, hWU x w.property.1, hWU y w.property.2⟩ := by
  classical
  obtain ⟨s, hsU⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (U i : Set X)) (fun i => (U i).isOpen) hU.ge
  have hcover : ⋃ i : s, (U i.val : Set X) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsU (mem_univ x))
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hxi⟩
  obtain ⟨W, r, hxW, hWU, hWQ, hWl⟩ :=
    exists_basis_refinement_covering_lifts_of_finite (fun i : s => U i.val)
      hcover Q hQ f hf hs (fun i j => g i.val j.val)
  exact ⟨W, fun x => (r x).val, hxW, hWU, hWQ, hWl⟩

end Smoothability
