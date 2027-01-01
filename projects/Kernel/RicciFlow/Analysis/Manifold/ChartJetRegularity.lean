/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Global finite regularity from actual preferred-chart representatives

The actual function is unchanged. Open interiors of compact chart cores cover
the manifold, so local regularity of its genuine chart representatives gives
global manifold regularity. No compatible-jet witness is substituted for it.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

omit [I.Boundaryless] in
/-- Open chart neighborhoods of a covering family of compact cores suffice for
regularity of the actual function; the cores themselves need not be open. -/
theorem contMDiff_of_chart_core_neighborhoods {ι : Type*}
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, (K i).carrier ⊆ U i)
    (m : ℕ) [IsManifold I m M] (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ m (φ ∘ (extChartAt I (K i).center).symm) (U i)) :
    ContMDiff I 𝓘(ℝ, ℝ) m φ := by
  intro y
  obtain ⟨i, x, hx, rfl⟩ := hcover y
  have hxt := (K i).subset_target hx
  have hsource : (extChartAt I (K i).center).symm x ∈ (chartAt H (K i).center).source := by
    rw [← extChartAt_source (I := I) (K i).center]
    exact (extChartAt I (K i).center).map_target hxt
  apply (contMDiffAt_iff_source_of_mem_source (I := I) (I' := 𝓘(ℝ, ℝ)) hsource).mpr
  rw [(extChartAt I (K i).center).right_inv hxt]
  exact ((hφ i).contDiffAt ((hU i).mem_nhds (hKU i hx))).contMDiffAt.contMDiffWithinAt

omit [I.Boundaryless] in
/-- Actual chart representatives on a covering family of open core interiors
supply manifold Cm regularity of the same actual function. -/
theorem contMDiff_of_chart_core_interiors {ι : Type*}
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' interior (K i).carrier)
    (m : ℕ) [IsManifold I m M] (φ : M → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ m (φ ∘ (extChartAt I (K i).center).symm)
      (interior (K i).carrier)) : ContMDiff I 𝓘(ℝ, ℝ) m φ := by
  intro y
  obtain ⟨i, x, hx, rfl⟩ := hcover y
  have hxt := (K i).subset_target (interior_subset hx)
  have hsource : (extChartAt I (K i).center).symm x ∈ (chartAt H (K i).center).source := by
    rw [← extChartAt_source (I := I) (K i).center]
    exact (extChartAt I (K i).center).map_target hxt
  apply (contMDiffAt_iff_source_of_mem_source (I := I) (I' := 𝓘(ℝ, ℝ)) hsource).mpr
  rw [(extChartAt I (K i).center).right_inv hxt]
  exact ((hφ i).contDiffAt (isOpen_interior.mem_nhds hx)).contMDiffAt.contMDiffWithinAt

end ChartedSpace
