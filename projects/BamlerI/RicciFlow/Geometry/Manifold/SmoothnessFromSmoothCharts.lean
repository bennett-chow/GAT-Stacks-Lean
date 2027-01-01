/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothnessOnCoordinateCover

/-! # Smoothness from genuine coordinate maps for an arbitrary manifold model -/
set_option autoImplicit false
noncomputable section
open Set Filter IsManifold
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {M E F V H κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth coordinate maps into a vector space can certify smoothness in the
original manifold model. This permits Euclidean coordinates without replacing
the manifold's charted-space instance. Relative endpoint neighborhoods suffice. -/
theorem contMDiffOn_of_smooth_coordinate_cover
    (f : M → F) (S : Set M) (chart : κ → OpenPartialHomeomorph M E)
    (D : κ → Set E)
    (hchart : ∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞ (chart i) (chart i).source)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ D i ∧
      (chart i).source ∩ chart i ⁻¹' D i ∈ 𝓝[S] x)
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun y => f ((chart i).symm y)) (D i)) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ f S := by
  intro x hx
  obtain ⟨i, hsource, hD, hnhds⟩ := hcover x hx
  have hcoord := (hchart i x hsource).mono (inter_subset_left (t := chart i ⁻¹' D i))
  have hcomp := ((hf i).contMDiffOn (chart i x) hD).comp x hcoord (fun y hy => hy.2)
  have heq : EqOn f (fun y => f ((chart i).symm (chart i y)))
      ((chart i).source ∩ chart i ⁻¹' D i) := by
    intro y hy
    exact congrArg f ((chart i).left_inv hy.1).symm
  exact (hcomp.congr_of_mem (fun y hy => heq hy) ⟨hsource, hD⟩).mono_of_mem_nhdsWithin hnhds

end RicciFlow.Geometry.Manifold
