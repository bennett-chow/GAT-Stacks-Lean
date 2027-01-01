/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VanKampenInclusion
public import Smoothability.Topology.SimplyConnectedUnion
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-! # Adjoining simply connected pieces gives surjections on actual fundamental groups -/

public section
noncomputable section

open Set Topology
open scoped Monoid.Coprod

namespace Smoothability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Surjectivity of an actual induced map is independent of the chosen source basepoint. -/
theorem fundamentalGroup_map_surjective_of_path (f : C(X, Y)) {x y : X} (γ : Path x y)
    (h : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  let a := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  let b := FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)
  have he : (FundamentalGroup.map f y : _ → _) =
      b ∘ (FundamentalGroup.map f x) ∘ a.symm := by
    funext g
    have hh := FundamentalGroup.map_fundamentalGroupMulEquivOfPath f γ (a.symm g)
    simpa only [a, b, Function.comp_apply, MulEquiv.apply_symm_apply] using hh
  rw [he]
  exact b.surjective.comp (h.comp a.symm.surjective)

/-- Adding a simply connected piece along a path-connected overlap introduces
no new fundamental-group generators. The surjection is the original inclusion. -/
theorem fundamentalGroup_map_subtypeVal_surjective_of_cover {A B : Set X}
    (hCover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsSimplyConnected B)
    (hAB : IsPathConnected (A ∩ B)) (x : A) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A) x) := by
  let : SimplyConnectedSpace B := hB.simplyConnectedSpace
  obtain ⟨z, hzA, hzB⟩ := hAB.nonempty
  let zA : A := ⟨z, hzA⟩
  have hinl : Function.Surjective
      (Monoid.Coprod.inl : FundamentalGroup A zA →*
        (FundamentalGroup A zA ∗ FundamentalGroup B ⟨z, hzB⟩)) := by
    intro g
    refine ⟨Monoid.Coprod.fst g, ?_⟩
    induction g using Monoid.Coprod.induction_on with
    | inl g => rfl
    | inr g => rw [Subsingleton.elim g 1, map_one, map_one, map_one]
    | mul g h hg hh => rw [map_mul, map_mul, hg, hh]
  have hz : Function.Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal A) zA) := by
    have hv := TauCeti.vanKampenLift_surjective hzA hzB hCover hA hB.isPathConnected hAB
    have he : (TauCeti.vanKampenLift A B z hzA hzB) ∘ Monoid.Coprod.inl =
        (FundamentalGroup.map (ContinuousMap.subtypeVal A) zA : _ → _) :=
      funext fun g => TauCeti.vanKampenLift_apply_inl A B z hzA hzB (g := g)
    rw [← he]
    exact hv.comp hinl
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  exact fundamentalGroup_map_surjective_of_path _ (PathConnectedSpace.somePath zA x) hz

/-- The actual inclusion into a union is surjective on fundamental groups when
the newly adjoined open set is simply connected and the overlap is path connected. -/
theorem fundamentalGroup_map_inclusion_union_surjective {A B : Set X}
    (hAo : IsOpen A) (hBo : IsOpen B) (hA : IsPathConnected A)
    (hB : IsSimplyConnected B) (hAB : IsPathConnected (A ∩ B)) (x : A) :
    Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion (subset_union_left : A ⊆ A ∪ B)) x) := by
  let U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  let e : U ≃ₜ A := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (by simpa only [Subtype.range_coe] using (subset_union_left : A ⊆ A ∪ B))
  have hc : interior U ∪ interior V = univ := by
    rw [(hAo.preimage continuous_subtype_val).interior_eq,
      (hBo.preimage continuous_subtype_val).interior_eq]
    ext y
    simpa only [U, V, mem_union, mem_preimage, mem_univ, iff_true] using y.property
  have hs := fundamentalGroup_map_subtypeVal_surjective_of_cover hc
    (hA.preimage_coe subset_union_left) (hB.preimage_coe subset_union_right)
    (hAB.preimage_coe (inter_subset_left.trans subset_union_left)) (e.symm x)
  have he : ContinuousMap.inclusion (subset_union_left : A ⊆ A ∪ B) =
      (ContinuousMap.subtypeVal U).comp (ContinuousMap.ofClass e.symm) := by
    ext a : 1
    apply Subtype.ext
    exact (congrArg Subtype.val (e.apply_symm_apply a)).symm
  rw [he, FundamentalGroup.map_comp]
  exact hs.comp (e.symm.toHomotopyEquiv.fundamentalGroup_map_bijective x).surjective

end Smoothability
