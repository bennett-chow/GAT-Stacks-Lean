/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Support
import Mathlib.Algebra.FiniteSupport.Defs
import Mathlib.Algebra.BigOperators.Finprod

/-! # Finite fibers and neighborhood control on a compact support

These topological facts supply the finite-branch step for a weighted pushforward
under a map that is locally injective near the support of its weight.
No global injectivity or finiteness of the full unweighted fibers is asserted.
-/

set_option autoImplicit false
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map locally injective near every point of a compact set has
finite fibers inside that set. The ambient fibers may be infinite. -/
theorem IsCompact.finite_inter_fiber_of_locally_injective [T1Space Y]
    {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : Continuous f)
    (hloc : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U) (y : Y) :
    (S ∩ f ⁻¹' {y}).Finite := by
  apply (hS.inter_right (isClosed_singleton.preimage hf)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, hU, hxU, hinj⟩ := hloc x hx.1
  refine ⟨U, hU, ?_⟩
  ext z
  constructor
  · intro hz
    exact mem_singleton_iff.mpr (hinj hz.1 hxU (hz.2.2.trans hx.2.symm))
  · rintro rfl
    exact ⟨hxU, hx⟩

/-- The actual restriction of a compactly supported weight to each fiber
has finite support when the map is locally injective near its closed support. -/
theorem HasCompactSupport.hasFiniteSupport_fiber_of_locally_injective
    [T1Space Y] {V : Type*} [Zero V] {w : X → V} (hw : HasCompactSupport w)
    {f : X → Y} (hf : Continuous f)
    (hloc : ∀ x ∈ tsupport w, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U) (y : Y) :
    Function.HasFiniteSupport (fun x : f ⁻¹' {y} => w x) := by
  have hfin := hw.finite_inter_fiber_of_locally_injective hf hloc y
  apply (hfin.preimage (f := fun x : f ⁻¹' {y} => (x : X))
    Subtype.val_injective.injOn).subset
  intro x hx
  exact ⟨subset_closure hx, x.property⟩

/-- A neighborhood of a compact fiber captures all nearby preimages in the
compact set. This lets finitely many inverse branches describe a weighted sum
on an actual target neighborhood, including points where the weight vanishes. -/
theorem IsCompact.exists_open_preimage_subset_of_fiber_subset [T2Space Y]
    {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : Continuous f)
    {y : Y} {U : Set X} (hU : IsOpen U) (hcover : S ∩ f ⁻¹' {y} ⊆ U) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ S ∩ f ⁻¹' V ⊆ U := by
  let V := (f '' (S ∩ Uᶜ))ᶜ
  have hV : IsOpen V := ((hS.inter_right hU.isClosed_compl).image hf).isClosed.isOpen_compl
  have hyV : y ∈ V := by
    rintro ⟨x, hx, hxy⟩
    exact hx.2 (hcover ⟨hx.1, hxy⟩)
  refine ⟨V, hV, hyV, ?_⟩
  intro x hx
  by_contra hxU
  exact hx.2 ⟨x, ⟨hx.1, hxU⟩, rfl⟩

/-- The sum of a compactly supported weight over fibers vanishes outside the
compact image of its closed support. This support statement needs no local
injectivity; finiteness of the contributing fibers is a separate conclusion. -/
theorem HasCompactSupport.finsum_fiber [T2Space Y] {V : Type*} [AddCommMonoid V]
    {w : X → V} (hw : HasCompactSupport w) {f : X → Y} (hf : Continuous f) :
    HasCompactSupport (fun y => ∑ᶠ x : f ⁻¹' {y}, w x) := by
  apply HasCompactSupport.intro (K := f '' tsupport w) (hw.image hf)
  intro y hy
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  by_contra hx
  exact hy ⟨x, subset_closure hx, x.property⟩
