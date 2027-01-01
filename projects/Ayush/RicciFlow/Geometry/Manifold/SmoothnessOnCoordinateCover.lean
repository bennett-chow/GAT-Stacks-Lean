/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smoothness from coordinate patches covering relative neighborhoods -/
set_option autoImplicit false
noncomputable section
open Set Filter IsManifold
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {M E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Smooth coordinate restrictions give manifold smoothness on any set whose
points have a relative neighborhood in one patch. Coordinate patches may be
closed at a time endpoint; they need not be open in the full model space. -/
theorem contMDiffOn_of_coordinate_neighborhood_cover
    (f : M → F) (S : Set M) (chart : κ → OpenPartialHomeomorph M E)
    (V : κ → Set E)
    (hchart : ∀ i, chart i ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ V i ∧
      (chart i).source ∩ chart i ⁻¹' V i ∈ 𝓝[S] x)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun y => f ((chart i).symm y)) (V i)) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f S := by
  intro x hx
  obtain ⟨i, hsource, hV, hnhds⟩ := hcover x hx
  have hcoord := (contMDiffAt_of_mem_maximalAtlas (hchart i) hsource).contMDiffWithinAt
    (s := (chart i).source ∩ chart i ⁻¹' V i)
  have hcomp := ((hf i).contMDiffOn (chart i x) hV).comp x hcoord
    (fun y hy => hy.2)
  have heq : EqOn f (fun y => f ((chart i).symm (chart i y)))
      ((chart i).source ∩ chart i ⁻¹' V i) := by
    intro y hy
    exact congrArg f ((chart i).left_inv hy.1).symm
  exact (hcomp.congr_of_mem (fun y hy => heq hy) ⟨hsource, hV⟩).mono_of_mem_nhdsWithin hnhds

end RicciFlow.Geometry.Manifold
