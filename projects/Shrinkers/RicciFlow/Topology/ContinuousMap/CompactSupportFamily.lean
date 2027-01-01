/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Uniform endpoint convergence with one compact spatial support -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace RicciFlow.Topology

/-- Joint continuity and one compact spatial support give global uniform
convergence to an ordinary endpoint, also along a one-sided time domain. -/
theorem tendstoUniformly_of_continuousOn_common_compact_support
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {S : Set T} {q : T} (hq : q ∈ S) {K : Set X} (hK : IsCompact K)
    {h : T → X → ℝ} (hh : ContinuousOn (Function.uncurry h) (S ×ˢ univ))
    (hz : ∀ t ∈ S, ∀ x ∉ K, h t x = 0) :
    TendstoUniformly h (h q) (𝓝[S] q) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨V, hV, hb⟩ := hK.mem_uniformity_of_prod
    (hh.mono (Set.prod_mono Subset.rfl (subset_univ K))) hq
    (Metric.dist_mem_uniformity hε)
  filter_upwards [hV, self_mem_nhdsWithin] with t ht htS
  intro x
  by_cases hx : x ∈ K
  · simpa only [Set.mem_ofPred_eq, dist_comm] using hb t ht x hx
  · simpa only [hz t htS x hx, hz q hq x hx, dist_self] using hε

end RicciFlow.Topology
