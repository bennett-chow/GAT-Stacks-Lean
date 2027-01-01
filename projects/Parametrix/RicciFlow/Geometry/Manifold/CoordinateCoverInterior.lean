/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Relative coordinate neighborhoods cover the interior by open patches -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Geometry.Manifold
variable {M E κ : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- A cover by relative coordinate neighborhoods restricts to a cover of the
set interior by the interiors of the same coordinate sets. -/
theorem coordinate_interior_cover_of_relative_cover
    (S : Set M) (chart : κ → OpenPartialHomeomorph M E) (V : κ → Set E)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ V i ∧
      (chart i).source ∩ chart i ⁻¹' V i ∈ 𝓝[S] x) :
    ∀ x ∈ interior S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ interior (V i) := by
  intro x hx
  obtain ⟨i, hs, _, hn⟩ := hcover x (interior_subset hx)
  refine ⟨i, hs, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at hn
  have htarget := (chart i).map_source hs
  have hcont := (chart i).symm.continuousOn.continuousAt
    ((chart i).open_target.mem_nhds htarget)
  have hpre : (chart i).symm ⁻¹' ((chart i).source ∩ chart i ⁻¹' V i) ∈
      𝓝 (chart i x) := by
    apply hcont.tendsto.eventually
    have hn' : ∀ᶠ z in 𝓝 x, z ∈ (chart i).source ∩ chart i ⁻¹' V i := hn
    simpa only [(chart i).left_inv hs] using hn'
  filter_upwards [hpre, (chart i).open_target.mem_nhds htarget] with y hy hyt
  have hv : chart i ((chart i).symm y) ∈ V i := hy.2
  rwa [(chart i).right_inv hyt] at hv

end RicciFlow.Geometry.Manifold
