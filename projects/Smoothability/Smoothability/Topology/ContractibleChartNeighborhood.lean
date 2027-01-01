/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
/-! # Open contractible neighborhoods in real topological manifolds. -/
public section
noncomputable section
open Set Metric TopologicalSpace
namespace Smoothability

/-- Every open neighborhood in a manifold modeled on a real normed vector space
contains an open contractible neighborhood of the same point. -/
theorem exists_contractible_open_subset
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
    (x : X) (O : Opens X) (hx : x ∈ O) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ O ∧ ContractibleSpace W := by
  let e := chartAt E x
  have hxs : x ∈ e.source := mem_chart_source E x
  have hxO : e x ∈ e.target ∩ e.symm ⁻¹' (O : Set X) :=
    ⟨e.map_source hxs, by
      change e.symm (e x) ∈ O
      rw [e.left_inv hxs]
      exact hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (e.isOpen_inter_preimage_symm O.isOpen) (e x) hxO
  have htarget : ball (e x) r ⊆ e.target := fun y hy => (hball hy).1
  let W : Opens X := ⟨e.symm '' ball (e x) r,
    e.isOpen_image_symm_of_subset_target isOpen_ball htarget⟩
  have he : ball (e x) r ≃ₜ W := e.symm.homeomorphOfImageSubsetSource htarget rfl
  have : ContractibleSpace (ball (e x) r) :=
    (convex_ball (e x) r).contractibleSpace ⟨e x, mem_ball_self hr⟩
  refine ⟨W, ⟨e x, mem_ball_self hr, e.left_inv hxs⟩, ?_, he.symm.contractibleSpace⟩
  rintro z ⟨y, hy, rfl⟩
  exact (hball hy).2

/-- Every open cover of a real topological manifold has a refinement by actual open
contractible domains. Each new domain contains its indexing base point. -/
theorem exists_contractible_open_refinement
    (E : Type*) {X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ) :
    ∃ (W : X → Opens X) (r : X → ι),
      (∀ x, x ∈ W x) ∧ (∀ x, W x ≤ U (r x)) ∧ ∀ x, ContractibleSpace (W x) := by
  classical
  have hindex (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hU.symm ▸ mem_univ x)
  choose r hr using hindex
  choose W hxW hWU hWc using fun x => exists_contractible_open_subset (E := E) x (U (r x)) (hr x)
  exact ⟨W, r, hxW, hWU, hWc⟩

/-- Two open covers admit a common contractible refinement in the original manifold.
No compactness, metric or hypotheses on intersections are required. -/
theorem exists_contractible_common_refinement
    (E : Type*) {X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
    (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
    (V : κ → Opens X) (hV : ⋃ i, (V i : Set X) = univ) :
    ∃ (W : X → Opens X) (r : X → ι) (s : X → κ),
      (⋃ x, (W x : Set X) = univ) ∧ (∀ x, W x ≤ U (r x)) ∧
        (∀ x, W x ≤ V (s x)) ∧ ∀ x, ContractibleSpace (W x) := by
  have hcover : ⋃ ij : ι × κ, ((U ij.1 ⊓ V ij.2 : Opens X) : Set X) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU.symm ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hV.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩
  obtain ⟨W, t, hxW, hWt, hWc⟩ :=
    exists_contractible_open_refinement E (fun ij : ι × κ => U ij.1 ⊓ V ij.2) hcover
  exact ⟨W, fun x => (t x).1, fun x => (t x).2,
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨x, hxW x⟩),
    fun _ _ hx => (hWt _ hx).1, fun _ _ hx => (hWt _ hx).2, hWc⟩

end Smoothability
