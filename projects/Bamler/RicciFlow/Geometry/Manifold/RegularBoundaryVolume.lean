/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundary
import RicciFlow.Analysis.Calculus.Inverse.FiniteScalarSubmersion
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # C1 regular boundary charts and ambient volume zero

Only C1 defining functions and their actual local inverses are used. No smooth
signed-distance function, positive reach, or higher regularity is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold

/-- A continuous local defining function vanishes on the actual frontier. -/
theorem definingFunction_eq_zero_on_frontier
    {E : Type*} [TopologicalSpace E] {S U : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U)
    (hside : ∀ y ∈ U, y ∈ S ↔ f y < 0)
    {x : E} (hx : x ∈ frontier S) (hxU : x ∈ U) : f x = 0 := by
  have hfc := hf x hxU |>.continuousAt (hU.mem_nhds hxU)
  apply le_antisymm
  · by_contra h
    have hp : 0 < f x := lt_of_not_ge h
    have hn : {y | 0 < f y} ∩ U ∈ 𝓝 x :=
      (hfc.eventually (lt_mem_nhds hp)).and (hU.mem_nhds hxU)
    obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx) _ hn
    exact (not_lt_of_gt hy.1) ((hside y hy.2).mp hyS)
  · by_contra h
    have hp : f x < 0 := lt_of_not_ge h
    have hn : {y | f y < 0} ∩ U ∈ 𝓝 x :=
      (hfc.eventually (gt_mem_nhds hp)).and (hU.mem_nhds hxU)
    have hc : x ∈ closure Sᶜ := by rw [closure_compl]; exact hx.2
    obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.mp hc _ hn
    exact hyS ((hside y hy.2).mpr hy.1)

/-- A C1 regular boundary has an actual C1 coordinate chart in which its
frontier lies in the zero-coordinate hyperplane, and the domain is the negative side. -/
theorem HasRegularBoundary.exists_C1_flattening {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier S) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))),
      x ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ y ∈ e.source, y ∈ S ↔ e y 0 < 0) ∧
      (∀ y ∈ frontier S ∩ e.source, e y 0 = 0) := by
  obtain ⟨U, f, hU, hxU, hf, _, hdf, hside⟩ := hS x hx
  have hfc : ContDiffOn ℝ 1 f U := contMDiffOn_iff_contDiffOn.mp hf
  have hdf' : fderiv ℝ f x ≠ 0 := by
    intro hz
    apply hdf
    rw [mfderiv_eq_fderiv, hz]
    simp
  obtain ⟨e, hxe, heU, he, hei, heq, _⟩ :=
    RicciFlow.Analysis.exists_scalar_euclidean_coordinates_of_ne_zero
      (by norm_num : (1 : ℕ∞ω) ≠ 0) hfc hU hxU hdf'
  refine ⟨e, hxe, he, hei, ?_, ?_⟩
  · intro y hy
    rw [heq]
    exact hside y (heU hy)
  · intro y hy
    rw [heq]
    exact definingFunction_eq_zero_on_frontier hU hfc.continuousOn hside hy.1 (heU hy.2)

/-- The coordinate hyperplane has zero ambient Euclidean volume. -/
theorem volume_coordinate_hyperplane_eq_zero {n : ℕ} :
    volume {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} = 0 := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0
  have hproper : L.ker ≠ ⊤ := by
    intro he
    have hm : EuclideanSpace.single 0 (1 : ℝ) ∈ L.ker := by rw [he]; trivial
    simp [L] at hm
  exact Measure.addHaar_submodule volume L.ker hproper

/-- Each regular boundary point has an actual open coordinate neighborhood
whose frontier portion has zero ambient volume. -/
theorem HasRegularBoundary.exists_open_frontier_volume_zero {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier S) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ volume (frontier S ∩ U) = 0 := by
  obtain ⟨e, hxe, _, hei, _, hfront⟩ := hS.exists_C1_flattening hx
  refine ⟨e.source, e.open_source, hxe, ?_⟩
  have hnull : volume (e.target ∩ {y | y 0 = 0}) = 0 :=
    measure_mono_null inter_subset_right volume_coordinate_hyperplane_eq_zero
  have himage : volume (e.symm '' (e.target ∩ {y | y 0 = 0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume ((hei.differentiableOn (by norm_num)).mono inter_subset_left) hnull
  apply measure_mono_null _ himage
  intro y hy
  exact ⟨e y, ⟨e.map_source hy.2, hfront y hy⟩, e.left_inv hy.2⟩

/-- A compact C1 regular frontier has zero ambient volume. -/
theorem HasRegularBoundary.volume_frontier_eq_zero_of_isCompact {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    (hK : IsCompact (frontier S)) : volume (frontier S) = 0 := by
  apply hK.measure_zero_of_nhdsWithin
  intro x hx
  obtain ⟨U, hU, hxU, hnull⟩ := hS.exists_open_frontier_volume_zero hx
  refine ⟨frontier S ∩ U, ?_, hnull⟩
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))

/-- Closing a relatively compact C1 regular domain does not add ambient volume. -/
theorem HasRegularBoundary.volume_closure_eq {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    (hK : IsCompact (closure S)) : volume (closure S) = volume S := by
  apply le_antisymm
  · calc
      volume (closure S) ≤ volume (S ∪ frontier S) := measure_mono (by
        intro x hx
        by_cases h : x ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨hx, fun hi => h (interior_subset hi)⟩)
      _ ≤ volume S + volume (frontier S) := measure_union_le _ _
      _ = volume S := by
        rw [hS.volume_frontier_eq_zero_of_isCompact
          (hK.of_isClosed_subset isClosed_frontier frontier_subset_closure), add_zero]
  · exact measure_mono subset_closure

end RicciFlow.Geometry.Manifold
