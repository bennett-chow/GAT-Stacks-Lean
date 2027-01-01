/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Local uniform convergence from a relative coordinate cover -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Geometry.Manifold
variable {M E V κ ι : Type*} [TopologicalSpace M] [TopologicalSpace E] [UniformSpace V]

/-- Uniform convergence on coordinate patches covering relative neighborhoods
implies local uniform convergence on the original set, hence uniform convergence
on each compact subset. No global uniform geometric bound is required. -/
theorem tendstoLocallyUniformlyOn_of_coordinate_neighborhood_cover
    (f : ι → M → V) (g : M → V) (l : Filter ι) (S : Set M)
    (chart : κ → OpenPartialHomeomorph M E) (D : κ → Set E)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ D i ∧
      (chart i).source ∩ chart i ⁻¹' D i ∈ 𝓝[S] x)
    (hlim : ∀ i, TendstoUniformlyOn (fun n y => f n ((chart i).symm y))
      (fun y => g ((chart i).symm y)) l (D i)) :
    TendstoLocallyUniformlyOn f g l S := by
  intro W hW x hx
  obtain ⟨i, _, _, hnhds⟩ := hcover x hx
  refine ⟨(chart i).source ∩ chart i ⁻¹' D i, hnhds, ?_⟩
  filter_upwards [hlim i W hW] with n hn
  intro y hy
  simpa only [(chart i).left_inv hy.1] using hn (chart i y) hy.2

end RicciFlow.Geometry.Manifold
