/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.IsLocalHomeomorph.CompactBranches
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # Smooth finite inverse branches near compactly supported data

The branches are produced from compactness and the actual local diffeomorphism.
Their inverses are smooth by the existing local inverse theorem. No finite
covering degree or preselected inverse branches are assumed.
-/

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [ChartedSpace H' Y] {f : X → Y} {k : ℕ∞ω}

/-- Every topological inverse branch of an actual local diffeomorphism is smooth. -/
theorem OpenPartialHomeomorph.contMDiffOn_symm_of_isLocalDiffeomorph
    (e : OpenPartialHomeomorph X Y) (hf : IsLocalDiffeomorph I J k f) (he : f = e) :
    ContMDiffOn J I k e.symm e.target := by
  intro y hy
  have hx : e.symm y ∈ e.source := e.map_target hy
  have hc : ContMDiffAt I I k (e.symm ∘ f) (e.symm y) := by
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with x hx'
    change e.symm (f x) = x
    rw [he]
    exact e.left_inv hx'
  have hi := (hf (e.symm y)).contMDiffAt_of_comp hc
  rw [he, e.right_inv hy] at hi
  exact hi.contMDiffWithinAt

variable [T2Space X] [T2Space Y]

/-- Finitely many disjoint smooth inverse branches capture all compactly
supported contributions over a neighborhood of every base point. -/
theorem IsLocalDiffeomorph.exists_finite_inverseBranches_near_compact
    (hf : IsLocalDiffeomorph I J k f) {K : Set X} (hK : IsCompact K) (y : Y) :
    ∃ (s : Finset X) (V : Set Y) (e : X → OpenPartialHomeomorph X Y),
      IsOpen V ∧ y ∈ V ∧
      (∀ x ∈ s, f = e x ∧ V ⊆ (e x).target ∧ ContMDiffOn J I k (e x).symm V) ∧
      (s : Set X).PairwiseDisjoint (fun x => (e x).source) ∧
      (∀ z ∈ K, f z ∈ V → ∃ x ∈ s, z ∈ (e x).source) := by
  obtain ⟨s, V, e, hV, hy, he, hd, hcover⟩ :=
    hf.isLocalHomeomorph.exists_finite_branches_near_compact hK y
  refine ⟨s, V, e, hV, hy, ?_, hd, hcover⟩
  intro x hx
  exact ⟨(he x hx).1, (he x hx).2,
    ((e x).contMDiffOn_symm_of_isLocalDiffeomorph hf (he x hx).1).mono (he x hx).2⟩
