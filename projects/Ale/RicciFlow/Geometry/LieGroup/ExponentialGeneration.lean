/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialLocal
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen

/-! # Generation by the actual Lie-group exponential

The exponential of every zero neighborhood contains an identity neighborhood.
Consequently these exponentials generate every connected finite-dimensional
real Lie group. Closure here is algebraic subgroup generation, not topological
closure.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Exponentiating any zero neighborhood gives an identity neighborhood. -/
theorem exp_image_mem_nhds_one {U : Set (GroupLieAlgebra I G)} (hU : U ∈ 𝓝 0) :
    exp '' U ∈ 𝓝 (1 : G) := by
  let h := isLocalDiffeomorphAt_exp_zero (I := I) (G := G)
  have hinv : h.localInverse ⁻¹' U ∈ 𝓝 (exp (0 : GroupLieAlgebra I G)) := by
    apply h.continuousAt_localInverse
    rwa [h.localInverse_left_inv h.localInverse_mem_target]
  have hs := h.localInverse_open_source.mem_nhds h.localInverse_mem_source
  have hr : exp '' U ∈ 𝓝 (exp (0 : GroupLieAlgebra I G)) :=
    mem_of_superset (inter_mem hs hinv) fun y hy =>
      ⟨h.localInverse y, hy.2, h.localInverse_right_inv hy.1⟩
  simpa only [exp_zero] using hr

/-- The actual Lie-group exponential has an identity neighborhood in its range. -/
theorem range_exp_mem_nhds_one : Set.range (exp (I := I) (G := G)) ∈ 𝓝 (1 : G) := by
  simpa only [image_univ] using exp_image_mem_nhds_one (I := I) (G := G)
    (U := Set.univ) Filter.univ_mem

/-- Exponentials of any zero neighborhood algebraically generate a connected
finite-dimensional real Lie group. -/
theorem closure_exp_image_eq_top [PreconnectedSpace G]
    {U : Set (GroupLieAlgebra I G)} (hU : U ∈ 𝓝 0) :
    Subgroup.closure (exp '' U) = ⊤ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let S := Subgroup.closure (exp '' U)
  have hopen : IsOpen (S : Set G) := S.isOpen_of_mem_nhds
    (mem_of_superset (exp_image_mem_nhds_one hU) Subgroup.subset_closure)
  have heq : (S : Set G) = Set.univ :=
    (show IsClopen (S : Set G) from ⟨S.isClosed_of_isOpen hopen, hopen⟩).eq_univ
      ⟨1, S.one_mem⟩
  exact SetLike.coe_injective heq

/-- Every element of a connected Lie group is a finite product of actual
exponentials and their inverses. -/
theorem closure_range_exp_eq_top [PreconnectedSpace G] :
    Subgroup.closure (Set.range (exp (I := I) (G := G))) = ⊤ := by
  simpa only [image_univ] using closure_exp_image_eq_top (I := I) (G := G)
    (U := Set.univ) Filter.univ_mem

end LieGroup

