/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VanKampenSurjection

/-! # Fundamental groups of finite open covers with disjoint outer pieces -/

public section
noncomputable section

open Set Topology

namespace Smoothability

variable {X ι : Type*} [TopologicalSpace X]

/-- Adding finitely many pairwise disjoint simply connected open pieces, each
with path-connected intersection with the central piece, adds no loop generators. -/
theorem finiteStarCover_pathConnected_and_surjective (A : Set X) (B : ι → Set X)
    (hAo : IsOpen A) (hA : IsPathConnected A) (hBo : ∀ i, IsOpen (B i))
    (hB : ∀ i, IsSimplyConnected (B i)) (hAB : ∀ i, IsPathConnected (A ∩ B i))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) (s : Finset ι) :
    IsPathConnected (A ∪ ⋃ i ∈ s, B i) ∧
      ∀ (h : A ⊆ A ∪ ⋃ i ∈ s, B i) (x : A),
        Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion h) x) := by
  classical
  let P : Set X → Prop := fun C => ∀ (h : A ⊆ C) (x : A),
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion h) x)
  change IsPathConnected (A ∪ ⋃ i ∈ s, B i) ∧ P (A ∪ ⋃ i ∈ s, B i)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
    refine ⟨hA, fun h x => ?_⟩
    have he : ContinuousMap.inclusion h = ContinuousMap.id A := by ext; rfl
    rw [he, FundamentalGroup.map_id]
    exact Function.surjective_id
  | @insert i s his ih =>
    let U := A ∪ ⋃ j ∈ s, B j
    have hUi : U ∩ B i = A ∩ B i := by
      ext x
      constructor
      · rintro ⟨hx, hxi⟩
        rcases hx with hxA | hxs
        · exact ⟨hxA, hxi⟩
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxs
          have hji : j ≠ i := fun h => his (h ▸ hj)
          exact ((disjoint_left.mp (hdisj hji)) hxj hxi).elim
      · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
    have hUo : IsOpen U := hAo.union
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => hBo j)
    have hUiC : IsPathConnected (U ∩ B i) := hUi ▸ hAB i
    have he : (A ∪ ⋃ j ∈ insert i s, B j) = U ∪ B i := by
      ext x
      simp [U, or_left_comm, or_comm]
    rw [he]
    refine ⟨ih.1.union (hB i).isPathConnected hUiC.nonempty, fun h x => ?_⟩
    have hs := fundamentalGroup_map_inclusion_union_surjective hUo (hBo i) ih.1 (hB i)
      hUiC ((ContinuousMap.inclusion (subset_union_left : A ⊆ U)) x)
    have hc : ContinuousMap.inclusion (subset_union_left.trans subset_union_left : A ⊆ U ∪ B i) =
        (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ B i)).comp
          (ContinuousMap.inclusion (subset_union_left : A ⊆ U)) := rfl
    change Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (subset_union_left.trans subset_union_left : A ⊆ U ∪ B i)) x)
    rw [hc, FundamentalGroup.map_comp]
    exact hs.comp (ih.2 subset_union_left x)

/-- For a finite cover with pairwise disjoint outer pieces, the central inclusion
is surjective on the actual fundamental group of the whole space. -/
theorem fundamentalGroup_map_subtypeVal_surjective_of_finiteStarCover [Finite ι]
    (A : Set X) (B : ι → Set X) (hAo : IsOpen A) (hA : IsPathConnected A)
    (hBo : ∀ i, IsOpen (B i)) (hB : ∀ i, IsSimplyConnected (B i))
    (hAB : ∀ i, IsPathConnected (A ∩ B i))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hcover : A ∪ ⋃ i, B i = univ) (x : A) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A) x) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let U := A ∪ ⋃ i ∈ (Finset.univ : Finset ι), B i
  have hU : U = univ := by simpa only [U, Finset.mem_univ, iUnion_true] using hcover
  let e : U ≃ₜ X := (Homeomorph.setCongr hU).trans (Homeomorph.Set.univ X)
  let k : C(A, U) := ContinuousMap.inclusion subset_union_left
  have hk := (finiteStarCover_pathConnected_and_surjective A B hAo hA hBo hB hAB
    hdisj Finset.univ).2 subset_union_left x
  have he : ContinuousMap.subtypeVal A = (ContinuousMap.ofClass e).comp k := rfl
  rw [he, FundamentalGroup.map_comp]
  exact (e.toHomotopyEquiv.fundamentalGroup_map_bijective (k x)).surjective.comp hk

end Smoothability
