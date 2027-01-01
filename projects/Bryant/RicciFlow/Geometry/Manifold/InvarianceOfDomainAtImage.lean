/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! # Invariance of domain with charts only at the point and its image -/
open Set Function Filter Topology
open scoped Topology
namespace RicciFlow.Geometry.Manifold
variable {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Qin's Euclidean invariance of domain applied in two local charts.
The target need only be a manifold near the particular image point. -/
theorem image_mem_nhds_of_local_charts (a : OpenPartialHomeomorph X E)
    (b : OpenPartialHomeomorph Y F) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (j : X → Y) (hc : Continuous j) (hi : Injective j) {x : X} (hx : x ∈ a.source)
    (hy : j x ∈ b.source) {U : Set X} (hU : IsOpen U) (hxu : x ∈ U) :
    j '' U ∈ 𝓝 (j x) := by
  let V := a.target ∩ a.symm ⁻¹' (U ∩ j ⁻¹' b.source)
  have hV : IsOpen V := a.isOpen_inter_preimage_symm (hU.inter (b.open_source.preimage hc))
  let f := b ∘ j ∘ a.symm
  have hf : ContinuousOn f V := b.continuousOn.comp
    (hc.comp_continuousOn (a.continuousOn_symm.mono inter_subset_left)) (fun _ hz => hz.2.2)
  have hinj : InjOn f V := fun z hz w hw hzw =>
    a.symm.injOn hz.1 hw.1 (hi (b.injOn hz.2.2 hw.2.2 hzw))
  have hop := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
    hd hV hf hinj
  have hr : f '' V ⊆ b.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact b.map_source hz.2.2
  have hoop := b.isOpen_image_symm_of_subset_target hop hr
  have hax : a x ∈ V := ⟨a.map_source hx,by
    change a.symm (a x) ∈ U ∧ j (a.symm (a x)) ∈ b.source
    rw [a.left_inv hx]
    exact ⟨hxu,hy⟩⟩
  have hpt : j x ∈ b.symm '' (f '' V) := by
    refine ⟨f (a x),⟨_,hax,rfl⟩,?_⟩
    simp only [f,comp_apply,a.left_inv hx,b.left_inv hy]
  apply mem_of_superset (hoop.mem_nhds hpt)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨a.symm z,hz.2.1,(b.left_inv hz.2.2).symm⟩

end RicciFlow.Geometry.Manifold
