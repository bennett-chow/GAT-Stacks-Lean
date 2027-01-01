/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.Connected.Basic

/-! # Transfer preconnectedness via the closed points of affine pieces

Apply this with X the source scheme in its Zariski topology, S a closed
fiber, Y the ordinary complex points of X and g evaluation at the closed
point of Spec ℂ. On an affine open U the U ∩ Z i are the irreducible
components of S ∩ U. No topological assumption on g is needed.
-/

namespace MMPCheck

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [JacobsonSpace X]

/-- Transfer a separation upstairs to two closed subsets covering S.
At a common point, work in one open chart. Two pieces through that point
meet in a closed point by the Jacobson property. -/
theorem preconnected_range_of_closed_point_pieces
    (g : Y → X) (onto : closedPoints X ⊆ range g)
    (S : Set X) (hs : IsClosed S) (hc : IsPreconnected S)
    (pieces : ∀ x ∈ S, ∃ (U : Set X) (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, y ∈ S → ∃ i, y ∈ Z i) ∧
      ∀ i, IsClosed (Z i) ∧ U ∩ Z i ⊆ S ∧ IsPreconnected (g ⁻¹' (U ∩ Z i))) :
    IsPreconnected (g ⁻¹' S) := by
  intro u v hu hv huv h₁ h₂
  let T : Set Y → Set X := fun s => g '' (g ⁻¹' S ∩ s)
  have hcover : S ⊆ closure (T u) ∪ closure (T v) := by
    rw [← closure_union]
    have h : S ∩ closedPoints X ⊆ T u ∪ T v := by
      intro x hx
      obtain ⟨y, rfl⟩ := onto hx.2
      rcases huv (show y ∈ g ⁻¹' S from hx.1) with h | h
      · exact Or.inl ⟨y, ⟨hx.1, h⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hx.1, h⟩, rfl⟩
    have hcl := closure_mono h
    rw [closure_inter_closedPoints hs] at hcl
    exact hcl
  have hit (s : Set Y) (h : (g ⁻¹' S ∩ s).Nonempty) : (S ∩ closure (T s)).Nonempty := by
    obtain ⟨p, hp⟩ := h
    exact ⟨g p, hp.1, subset_closure (s := T s) ⟨p, hp, rfl⟩⟩
  obtain ⟨x, hS, hx, hy⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure hcover (hit u h₁) (hit v h₂)
  obtain ⟨U, ι, hfin, Z, ho, hU, cover, data⟩ := pieces x hS
  let A := fun i : ι => g ⁻¹' (U ∩ Z i)
  have locate (s : Set Y) (h : x ∈ closure (T s)) :
      ∃ i, x ∈ Z i ∧ (A i ∩ s).Nonempty := by
    let B := fun i : ι => U ∩ Z i ∩ T s
    have hxB : x ∈ closure (⋃ i, B i) := by
      apply mem_closure_iff.mpr
      intro W hW hxW
      obtain ⟨_, ⟨hyW, hyU⟩, y, hys, rfl⟩ :=
        mem_closure_iff.mp h (W ∩ U) (hW.inter ho) ⟨hxW, hU⟩
      obtain ⟨i, hi⟩ := cover _ hyU hys.1
      exact ⟨g y, hyW, mem_iUnion.mpr ⟨i, ⟨hyU, hi⟩, y, hys, rfl⟩⟩
    rw [closure_iUnion_of_finite] at hxB
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
    have hxi : x ∈ Z i := closure_minimal (s := B i) (fun _ h => h.1.2) (data i).1 hi
    obtain ⟨_, _, ⟨hyU, hyZ⟩, y, hys, rfl⟩ :=
      mem_closure_iff.mp hi _ isOpen_univ (mem_univ _)
    exact ⟨i, hxi, y, ⟨hyU, hyZ⟩, hys.2⟩
  obtain ⟨j, hxj, hj⟩ := locate u hx
  obtain ⟨k, hxk, hk⟩ := locate v hy
  obtain ⟨z, hz, hz'⟩ := nonempty_inter_closedPoints
    (Z := U ∩ (Z j ∩ Z k)) ⟨x, hU, hxj, hxk⟩
    (ho.isLocallyClosed.inter ((data j).1.inter (data k).1).isLocallyClosed)
  obtain ⟨y, rfl⟩ := onto hz'
  have both (i : ι) (hiu : (A i ∩ u).Nonempty) (hiv : (A i ∩ v).Nonempty) :
      (g ⁻¹' S ∩ (u ∩ v)).Nonempty := by
    have hsub : A i ⊆ g ⁻¹' S := preimage_mono (data i).2.1
    exact ((data i).2.2 _ _ hu hv (hsub.trans huv) hiu hiv).mono
      (fun _ ha => ⟨hsub ha.1, ha.2⟩)
  have hyS : y ∈ g ⁻¹' S := (data j).2.1 ⟨hz.1, hz.2.1⟩
  rcases huv hyS with hzu | hzv
  · exact both k ⟨y, ⟨hz.1, hz.2.2⟩, hzu⟩ hk
  · exact both j hj ⟨y, ⟨hz.1, hz.2.1⟩, hzv⟩

end MMPCheck
