/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-! # Simply connected open unions with a common point -/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Simple connectivity is unchanged by viewing a subset inside a smaller ambient subspace. -/
theorem IsSimplyConnected.preimage_coe {U V : Set X} (hV : IsSimplyConnected V)
    (hVU : V ⊆ U) : IsSimplyConnected (((↑) : U → X) ⁻¹' V) := by
  let : SimplyConnectedSpace V := hV
  exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (by simpa only [Subtype.range_coe] using hVU)).toHomotopyEquiv.simplyConnectedSpace

/-- Two simply connected open sets with path-connected intersection have simply connected union. -/
theorem IsSimplyConnected.union_of_isOpen {U V : Set X}
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : IsPathConnected (U ∩ V)) :
    IsSimplyConnected (U ∪ V) := by
  let A : Set ↥(U ∪ V) := Subtype.val ⁻¹' U
  let B : Set ↥(U ∪ V) := Subtype.val ⁻¹' V
  let : SimplyConnectedSpace A := hU.preimage_coe subset_union_left
  let : SimplyConnectedSpace B := hV.preimage_coe subset_union_right
  apply TauCeti.simplyConnectedSpace_of_interior_union (A := A) (B := B)
  · rw [(hUo.preimage continuous_subtype_val).interior_eq,
      (hVo.preimage continuous_subtype_val).interior_eq]
    ext x
    simpa only [A, B, mem_union, mem_preimage, mem_univ, iff_true] using x.property
  · exact hUV.preimage_coe (inter_subset_left.trans subset_union_left)

/-- A nonempty finite family of simply connected open sets has simply connected union
when all its pairwise intersections are path connected and all sets share a point. -/
theorem isSimplyConnected_biUnion_finset_of_common_point {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (U : ι → Set X) (p : X) (hp : ∀ i ∈ s, p ∈ U i)
    (ho : ∀ i ∈ s, IsOpen (U i)) (hc : ∀ i ∈ s, IsSimplyConnected (U i))
    (hi : ∀ i ∈ s, ∀ j ∈ s, IsPathConnected (U i ∩ U j)) :
    IsSimplyConnected (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s his ih =>
    by_cases he : s = ∅
    · subst s
      simpa using hc i (Finset.mem_insert_self _ _)
    have hs' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    have hsi : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hsc := ih hs' (fun j hj => hp j (hsi j hj)) (fun j hj => ho j (hsi j hj))
      (fun j hj => hc j (hsi j hj))
      (fun j hj k hk => hi j (hsi j hj) k (hsi k hk))
    rw [show (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j by ext x; simp]
    apply (hc i (Finset.mem_insert_self _ _)).union_of_isOpen hsc
      (ho i (Finset.mem_insert_self _ _))
      (isOpen_iUnion fun j => isOpen_iUnion fun hj => ho j (hsi j hj))
    refine ⟨p, ⟨hp i (Finset.mem_insert_self _ _), ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := hs'
      exact mem_iUnion₂.mpr ⟨j, hj, hp j (hsi j hj)⟩
    · intro y hy
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy.2
      exact ((hi i (Finset.mem_insert_self _ _) j (hsi j hj)).joinedIn
        p ⟨hp i (Finset.mem_insert_self _ _), hp j (hsi j hj)⟩ y ⟨hy.1, hyj⟩).mono
        (fun z hz => ⟨hz.1, mem_iUnion₂.mpr ⟨j, hj, hz.2⟩⟩)

end
