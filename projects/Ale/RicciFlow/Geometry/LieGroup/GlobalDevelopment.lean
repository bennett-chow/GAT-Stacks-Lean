/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.DevelopmentUniqueManifold
import RicciFlow.Topology.Development.FlatBundle

/-! # Actual global continuation of C¹ Maurer–Cartan developments

Local C¹ maps with the specified actual logarithmic differential produce a
unique normalized global C¹ map on a simply connected manifold. The actual
differential proves locally constant transition quotients; a discrete-fiber
covering then produces global continuation. Completeness is not used here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]

/-- Actual local C¹ developments with a common logarithmic differential glue
uniquely after normalization on a simply connected manifold. The existence of
the global map, its regularity, and its actual differential are all conclusions. -/
theorem existsUnique_C1_global_development_of_local
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (hlocal : ∀ p : N, ∃ U : Set N, IsOpen U ∧ p ∈ U ∧ ∃ f : N → G,
      ContMDiffOn J I 1 f U ∧ ∀ x ∈ U,
        leftTrivializedDifferential (I := I) (J := J) f x = omega x)
    (p : N) (g₀ : G) :
    ∃! F : N → G, ContMDiff J I 1 F ∧ F p = g₀ ∧
      ∀ x, leftTrivializedDifferential (I := I) (J := J) F x = omega x := by
  choose U hU hp f hf hdf using hlocal
  have htrans (i j x : N) (hx : x ∈ U i ∩ U j) :
      ∀ᶠ y in 𝓝 x, f i y * (f j y)⁻¹ = f i x * (f j x)⁻¹ := by
    exact eventually_mul_inv_eq_of_leftTrivializedDifferential_eq_on_manifold
      ((hU i).inter (hU j))
      (((hf i).mdifferentiableOn (by simp)).mono inter_subset_left)
      (((hf j).mdifferentiableOn (by simp)).mono inter_subset_right)
      (fun y hy => (hdf i y hy.1).trans (hdf j y hy.2).symm) hx
  obtain ⟨F, hFp, hF⟩ := Topology.Development.exists_global_map_of_locally_constant_transitions
    U hU (fun x => ⟨x, hp x⟩) f htrans p g₀
  have hreg : ContMDiff J I 1 F := by
    intro x
    obtain ⟨a, ha⟩ := hF x x (hp x)
    have hlocal : ContMDiffAt J I 1 (fun y => a * f x y) x :=
      contMDiffAt_const.mul ((hf x).contMDiffAt ((hU x).mem_nhds (hp x)))
    exact hlocal.congr_of_eventuallyEq ha
  have hderiv (x : N) : leftTrivializedDifferential (I := I) (J := J) F x = omega x := by
    obtain ⟨a, ha⟩ := hF x x (hp x)
    have hfx := ((hf x).contMDiffAt ((hU x).mem_nhds (hp x))).mdifferentiableAt (by simp)
    have hm := leftTrivializedDifferential_mul
      (f := fun _ : N => a) mdifferentiableAt_const hfx
    simp only [leftTrivializedDifferential_const, ContinuousLinearMap.comp_zero, zero_add] at hm
    calc
      leftTrivializedDifferential (I := I) (J := J) F x =
          leftTrivializedDifferential (I := I) (J := J) (fun y => a * f x y) x := by
        unfold leftTrivializedDifferential
        have heq : F =ᶠ[𝓝 x] fun y => a * f x y := ha
        rw [heq.mfderiv_eq, heq.self_of_nhds]
        rfl
      _ = leftTrivializedDifferential (I := I) (J := J) (f x) x := hm
      _ = omega x := hdf x x (hp x)
  refine ⟨F, ⟨hreg, hFp, hderiv⟩, ?_⟩
  rintro F' ⟨hreg', hFp', hderiv'⟩
  funext x
  have h := eq_left_mul_of_leftTrivializedDifferential_eq_on_manifold
    (hreg'.mdifferentiable (by simp)) (hreg.mdifferentiable (by simp))
    (fun y => (hderiv' y).trans (hderiv y).symm) p x
  simpa only [hFp', hFp, mul_inv_cancel, one_mul] using h

end LieGroup
