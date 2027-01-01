/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.ShrinkingLemma
/-! # Simultaneous neighborhood control near finitely many closed sets. -/
public section
open Set TopologicalSpace
namespace Smoothability

/-- Local data near each of finitely many closed sets can be made simultaneous:
a closed set meeting the chosen neighborhood has its data on the whole neighborhood.
The only condition on the data is preservation under restricting an open domain. -/
theorem exists_open_nhds_control_finite_closed
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (P : ι → Opens X → Prop)
    (hP : ∀ i U V, U ≤ V → P i V → P i U)
    (x : X) (hloc : ∀ i, x ∈ C i → ∃ U : Opens X, x ∈ U ∧ P i U) :
    ∃ N : Opens X, x ∈ N ∧ ∀ i, ((N : Set X) ∩ C i).Nonempty → P i N := by
  classical
  have hW : ∀ i, ∃ W : Opens X, x ∈ W ∧
      (((W : Set X) ∩ C i).Nonempty → P i W) := by
    intro i
    by_cases hx : x ∈ C i
    · obtain ⟨U, hxU, hPU⟩ := hloc i hx
      exact ⟨U, hxU, fun _ => hPU⟩
    · exact ⟨⟨(C i)ᶜ, (hC i).isOpen_compl⟩, hx,
        fun ⟨y, hy⟩ => (hy.1 hy.2).elim⟩
  choose W hxW hWP using hW
  let N : Opens X := ⟨⋂ i, (W i : Set X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩
  have hNW (i : ι) : N ≤ W i := fun _ hy => mem_iInter.mp hy i
  refine ⟨N, mem_iInter.mpr hxW, fun i ⟨y, hy⟩ => ?_⟩
  exact hP i N (W i) (hNW i) (hWP i ⟨y, hNW i hy.1, hy.2⟩)

/-- A finite open cover admits a refinement whose domains belong to any specified
open neighborhood basis, and on whose nonempty overlaps all given locally defined,
restriction-stable pair data exist. No condition on the topology of the overlaps is used. -/
theorem exists_basis_refinement_with_pair_data
    {X ι : Type*} [TopologicalSpace X] [NormalSpace X] [Finite ι]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
    (Q : Opens X → Prop)
    (hQ : ∀ (x : X) (O : Opens X), x ∈ O → ∃ W : Opens X, x ∈ W ∧ W ≤ O ∧ Q W)
    (P : ι → ι → Opens X → Prop)
    (hP : ∀ i j O W, O ≤ W → P i j W → P i j O)
    (hloc : ∀ i j x, x ∈ U i ⊓ U j → ∃ O : Opens X, x ∈ O ∧ P i j O) :
    ∃ (W : X → Opens X) (r : X → ι),
      (∀ x, x ∈ W x) ∧ (∀ x, W x ≤ U (r x)) ∧ (∀ x, Q (W x)) ∧
        ∀ x y, ((W x : Set X) ∩ W y).Nonempty → P (r x) (r y) (W x ⊓ W y) := by
  classical
  obtain ⟨V, hVcover, hVopen, hVU⟩ := exists_iUnion_eq_closure_subset
    (fun i => (U i).isOpen) (fun _ => Set.toFinite _) hU
  have hN (x : X) : ∃ N : Opens X, x ∈ N ∧ ∀ ij : ι × ι,
      ((N : Set X) ∩ (closure (V ij.1) ∩ closure (V ij.2))).Nonempty → P ij.1 ij.2 N := by
    apply exists_open_nhds_control_finite_closed
      (fun ij : ι × ι => closure (V ij.1) ∩ closure (V ij.2))
      (fun _ => isClosed_closure.inter isClosed_closure)
      (fun ij => P ij.1 ij.2) (fun ij => hP ij.1 ij.2) x
    intro ij hx
    exact hloc ij.1 ij.2 x ⟨hVU _ hx.1, hVU _ hx.2⟩
  choose N hxN hNP using hN
  have hr (x : X) : ∃ i, x ∈ V i := by
    exact mem_iUnion.mp (hVcover.symm ▸ mem_univ x)
  choose r hr using hr
  have hW (x : X) : ∃ W : Opens X, x ∈ W ∧
      W ≤ N x ⊓ (⟨V (r x), hVopen (r x)⟩ : Opens X) ∧ Q W :=
    hQ x _ ⟨hxN x, hr x⟩
  choose W hxW hWN hWQ using hW
  refine ⟨W, r, hxW, fun x z hz => hVU _ (subset_closure ((hWN x hz).2)), hWQ, ?_⟩
  intro x y ⟨z, hzx, hzy⟩
  apply hP (r x) (r y) (W x ⊓ W y) (N x) (fun _ hw => (hWN x hw.1).1)
  exact hNP x (r x, r y) ⟨z, (hWN x hzx).1,
    subset_closure ((hWN x hzx).2), subset_closure ((hWN y hzy).2)⟩

end Smoothability
