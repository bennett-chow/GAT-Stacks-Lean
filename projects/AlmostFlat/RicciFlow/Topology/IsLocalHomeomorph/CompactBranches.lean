/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-! # Finitely many inverse branches near a compact set

A local homeomorphism has only finitely many points in each compact fiber.
Disjoint inverse neighborhoods of these points capture every nearby fiber
point lying in the compact set. This is the topological producer for sums of
compactly supported weights along fibers of a local diffeomorphism.
-/

open Set Topology
namespace IsLocalHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {f : X → Y}

omit [T2Space X] in
/-- The part of any fiber lying in a compact set is finite. -/
theorem finite_compact_fiber (hf : IsLocalHomeomorph f) {K : Set X}
    (hK : IsCompact K) (y : Y) : (K ∩ f ⁻¹' {y}).Finite := by
  apply (hK.inter_right (isClosed_singleton.preimage hf.continuous)).finite
  apply hf.isLocalHomeomorphOn.isDiscrete_of_image
  apply Set.Subsingleton.isDiscrete
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨z, hz, rfl⟩ := hb
  exact hx.2.trans hz.2.symm

/-- There is one disjoint inverse neighborhood for each compact-fiber point,
and their union captures all nearby fiber points in the compact set.
The returned maps retain the actual global forward function `f`. -/
theorem exists_finite_branches_near_compact (hf : IsLocalHomeomorph f) {K : Set X}
    (hK : IsCompact K) (y : Y) :
    ∃ (s : Finset X) (V : Set Y) (e : X → OpenPartialHomeomorph X Y),
      IsOpen V ∧ y ∈ V ∧
      (∀ x ∈ s, f = e x ∧ V ⊆ (e x).target) ∧
      (s : Set X).PairwiseDisjoint (fun x => (e x).source) ∧
      (∀ z ∈ K, f z ∈ V → ∃ x ∈ s, z ∈ (e x).source) := by
  classical
  let s := (hf.finite_compact_fiber hK y).toFinset
  obtain ⟨U, hU, hdis⟩ := (hf.finite_compact_fiber hK y).t2_separation
  choose a ha hfa using (fun x => hf x)
  let e (x : X) := (a x).restr (U x)
  have he (x : X) : f = e x := hfa x
  have hex (x : X) : x ∈ (e x).source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ (hU x).2]
    exact ⟨ha x, (hU x).1⟩
  have hd : (s : Set X).PairwiseDisjoint (fun x => (e x).source) := by
    intro x hx z hz hxz
    have hx' : x ∈ K ∩ f ⁻¹' {y} := by simpa [s] using hx
    have hz' : z ∈ K ∩ f ⁻¹' {y} := by simpa [s] using hz
    apply (hdis hx' hz' hxz).mono
    · intro p hp
      change p ∈ ((a x).restr (U x)).source at hp
      rw [OpenPartialHomeomorph.restr_source' _ _ (hU x).2] at hp
      exact hp.2
    · intro p hp
      change p ∈ ((a z).restr (U z)).source at hp
      rw [OpenPartialHomeomorph.restr_source' _ _ (hU z).2] at hp
      exact hp.2
  let W := ⋃ x ∈ s, (e x).source
  have hWo : IsOpen W := isOpen_iUnion fun x => isOpen_iUnion fun _ => (e x).open_source
  have hbad : IsClosed (f '' (K \ W)) :=
    ((hK.diff hWo).image hf.continuous).isClosed
  let V := (⋂ x ∈ s, (e x).target) \ (f '' (K \ W))
  have hInt : IsOpen (⋂ x ∈ s, (e x).target) :=
    isOpen_biInter_finset fun x _ => (e x).open_target
  have hVo : IsOpen V := hInt.sdiff hbad
  have hy : y ∈ V := by
    constructor
    · simp only [mem_iInter]
      intro x hx
      have hx' : f x = y := (show x ∈ K ∩ f ⁻¹' {y} by simpa [s] using hx).2
      rw [← hx', he x]
      exact (e x).map_source (hex x)
    · rintro ⟨x, hx, hxy⟩
      have hxs : x ∈ s := by simpa [s] using And.intro hx.1 hxy
      exact hx.2 (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxs, hex x⟩⟩)
  refine ⟨s, V, e, hVo, hy, ?_, hd, ?_⟩
  · intro x hx
    exact ⟨he x, fun z hz => mem_iInter.mp (mem_iInter.mp hz.1 x) hx⟩
  · intro z hzK hzV
    have hzW : z ∈ W := by
      by_contra hn
      exact hzV.2 ⟨z, ⟨hzK, hn⟩, rfl⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp hzW
    obtain ⟨hxs, hz⟩ := mem_iUnion.mp hx
    exact ⟨x, hxs, hz⟩

end IsLocalHomeomorph
