/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-! # Inclusion-induced fundamental-group isomorphisms from van Kampen -/

public section

noncomputable section

open Set
open scoped Monoid.Coprod

namespace Smoothability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Bijectivity of the actual induced fundamental-group map is independent of base point
within a path component. -/
theorem fundamentalGroup_map_bijective_of_path (f : C(X, Y)) {x y : X} (γ : Path x y)
    (h : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  let a := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  let b := FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)
  have he : (FundamentalGroup.map f y : _ → _) =
      b ∘ (FundamentalGroup.map f x) ∘ a.symm := by
    funext g
    have hh := FundamentalGroup.map_fundamentalGroupMulEquivOfPath f γ (a.symm g)
    simpa only [a, b, Function.comp_apply, MulEquiv.apply_symm_apply] using hh
  rw [he]
  exact b.bijective.comp (h.comp a.symm.bijective)

/-- Adding a simply connected open piece along a simply connected overlap does not
change the fundamental group; the isomorphism is induced by the actual inclusion. -/
theorem fundamentalGroup_map_subtypeVal_bijective_of_cover {A B : Set X}
    (hCover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsSimplyConnected B)
    (hAB : IsSimplyConnected (A ∩ B)) (x : A) :
    Function.Bijective (FundamentalGroup.map (ContinuousMap.subtypeVal A) x) := by
  let : SimplyConnectedSpace B := hB.simplyConnectedSpace
  obtain ⟨z, hzA, hzB⟩ := hAB.nonempty
  let zA : A := ⟨z, hzA⟩
  have hinl : Function.Bijective
      (Monoid.Coprod.inl : FundamentalGroup A zA →*
        (FundamentalGroup A zA ∗ FundamentalGroup B ⟨z, hzB⟩)) := by
    refine ⟨Monoid.Coprod.inl_injective, ?_⟩
    intro g
    refine ⟨Monoid.Coprod.fst g, ?_⟩
    induction g using Monoid.Coprod.induction_on with
    | inl g => rfl
    | inr g => rw [Subsingleton.elim g 1, map_one, map_one, map_one]
    | mul g h hg hh => rw [map_mul, map_mul, hg, hh]
  have hz : Function.Bijective (FundamentalGroup.map (ContinuousMap.subtypeVal A) zA) := by
    have hv := TauCeti.vanKampenLift_bijective hCover hA hB.isPathConnected hAB hzA hzB
    have he : (TauCeti.vanKampenLift A B z hzA hzB) ∘ Monoid.Coprod.inl =
        (FundamentalGroup.map (ContinuousMap.subtypeVal A) zA : _ → _) :=
      funext fun g => TauCeti.vanKampenLift_apply_inl A B z hzA hzB (g := g)
    rw [← he]
    exact hv.comp hinl
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  exact fundamentalGroup_map_bijective_of_path _ (PathConnectedSpace.somePath zA x) hz

/-- Package the inclusion-induced isomorphism without replacing its underlying map. -/
@[expose] def fundamentalGroupInclusionEquivOfCover {A B : Set X}
    (hCover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsSimplyConnected B)
    (hAB : IsSimplyConnected (A ∩ B)) (x : A) :
    FundamentalGroup A x ≃* FundamentalGroup X x :=
  MulEquiv.ofBijective _
    (fundamentalGroup_map_subtypeVal_bijective_of_cover hCover hA hB hAB x)

@[simp]
theorem fundamentalGroupInclusionEquivOfCover_apply {A B : Set X}
    (hCover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsSimplyConnected B)
    (hAB : IsSimplyConnected (A ∩ B)) (x : A) (g : FundamentalGroup A x) :
    fundamentalGroupInclusionEquivOfCover hCover hA hB hAB x g =
      FundamentalGroup.map (ContinuousMap.subtypeVal A) x g := rfl

end Smoothability
