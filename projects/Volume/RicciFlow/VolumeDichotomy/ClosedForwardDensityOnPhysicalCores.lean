/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceForwardFromPhysicalCores
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform comparison of densities on a common forward embedding -/
noncomputable section
open Set Filter Function
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform scalar and position comparisons on finitely many physical cores pass to the
common forward maps on every compact set. Overlaps and positive boundary mass are allowed. -/
theorem closedForward_uniform_density_on_compact_of_physical_cores
    {V N X : Type*} [TopologicalSpace V] [PseudoMetricSpace X] {J : Type*} [Finite J]
    {M : J → Type*} [∀ j, TopologicalSpace (M j)]
    (H : Set V) (cH : IsCompact H) (e : V → X) (ce : Continuous e)
    (S : ∀ j, Set (M j)) (cS : ∀ j, IsCompact (S j))
    (b : ∀ j, M j → X) (cb : ∀ j, ContinuousOn (b j) (S j))
    (a : ∀ j, ℕ → M j → N) (π : ℕ → N → X) (Φ : ℕ → V → N)
    (f : X → ℝ) (continuous : ContinuousOn f (e '' H ∪ ⋃ j, b j '' S j)) (k : ℕ → N → ℝ)
    (positions : ∀ j, TendstoUniformlyOn (fun i z => π i (a j i z)) (b j) atTop (S j))
    (densities : ∀ j, TendstoUniformlyOn (fun i z => k i (a j i z)) (f ∘ b j) atTop (S j))
    (inverse : ∀ᶠ i in atTop, ∀ x ∈ H, Φ i x ∈ ⋃ j, a j i '' S j ∧ π i (Φ i x) = e x) :
    TendstoUniformlyOn (fun i x => k i (Φ i x)) (f ∘ e) atTop H := by
  have compact : IsCompact (e '' H ∪ ⋃ j, b j '' S j) :=
    (cH.image ce).union (isCompact_iUnion fun j => (cS j).image_of_continuousOn (cb j))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε pos
  obtain ⟨δ,positive,close⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous continuous) (ε/2) (half_pos pos)
  filter_upwards [inverse,eventually_all.mpr (fun j => Metric.tendstoUniformlyOn_iff.mp
    (positions j) δ positive),eventually_all.mpr (fun j => Metric.tendstoUniformlyOn_iff.mp
    (densities j) (ε/2) (half_pos pos))] with i right position values x hx
  obtain ⟨j,z,hz,eq⟩ := mem_iUnion.mp (right x hx).1
  have near := position j z hz
  rw [eq,(right x hx).2] at near
  have left : b j z ∈ e '' H ∪ ⋃ k, b k '' S k := Or.inr (mem_iUnion.mpr ⟨j,z,hz,rfl⟩)
  have rightMem : e x ∈ e '' H ∪ ⋃ k, b k '' S k := Or.inl ⟨x,hx,rfl⟩
  have first := close (b j z) left (e x) rightMem near
  have other := values j z hz
  rw [eq] at other
  have est : dist (f (e x)) (f (b j z)) < ε/2 := by
    rw [dist_comm]
    exact first
  exact (dist_triangle _ (f (b j z)) _).trans_lt ((add_lt_add est other).trans_eq (add_halves ε))

end RicciFlow.VolumeDichotomy
