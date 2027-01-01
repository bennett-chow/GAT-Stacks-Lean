/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothnessFromSmoothCharts

/-! # Intrinsic within-smoothness from relative neighborhoods in inverse charts -/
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

/-- Smooth inverse-chart representations on sets whose images give relative
neighborhoods imply intrinsic within-smoothness, including boundary faces. -/
theorem contMDiffOn_of_inverse_chart_cover
    (f : M → F) (S : Set M) (chart : κ → OpenPartialHomeomorph M E)
    (D : κ → Set E) (hD : ∀ i, D i ⊆ (chart i).target)
    (hchart : ∀ i, ContMDiffOn I 𝓘(ℝ, E) ∞ (chart i) (chart i).source)
    (hcover : ∀ x ∈ S, ∃ i, (chart i).symm '' D i ∈ 𝓝[S] x)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ (chart i).symm) (D i)) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ f S := by
  apply contMDiffOn_of_smooth_coordinate_cover f S chart D hchart _ hf
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  rw [(chart i).symm_image_eq_source_inter_preimage (hD i)] at hi
  have hm := mem_of_mem_nhdsWithin hx hi
  exact ⟨i, hm.1, hm.2, hi⟩

end RicciFlow.Geometry.Manifold
