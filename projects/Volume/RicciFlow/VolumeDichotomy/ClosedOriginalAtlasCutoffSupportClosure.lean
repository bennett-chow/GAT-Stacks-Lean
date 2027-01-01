/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalHighRadiusSliceClosure
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange

/-! # Ambient closure of the region where a physical radius cutoff is active

A trajectory with a positive inner radius cannot acquire an endpoint outside
the selected atlas. The ambient metric slice can be used for this step
without assuming completeness for the induced smooth metric on the atlas.
-/
noncomputable section
open Set Function DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Take the ambient closure after embedding the nonzero cutoff into the
actual metric-flow slice. Its limit points still lie in this very atlas. -/
theorem original_atlas_contains_cutoff_support_closure
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (covers : ∀ z ∈ P.originalSelectedSmoothLocus full hH σ,
      ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z)
    (τ : (P.originalOpenPairs none).times) {n : ℕ} (dim : Module.finrank ℝ E = n) {r : ℝ}
    (hr : 0 < r) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K τ n
    let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
    ∀ χ : V → ℝ, (∀ (j : ι) (p : (K j).lim.Carrier) (ht : τ.val ∈ (K j).lim.times)
      (x : V), (K j).lim.slice ⟨τ,ht⟩ p = e x →
        P.originalAncientChartRadius σ (K j) τ p ≤ ENNReal.ofReal r → χ x = 0) →
      closure (e '' support χ) ⊆ range e := by
  intro F V e χ zero
  have within := P.original_smooth_locus_contains_high_radius_slice_closure full hH hpole
    σ hσ stable τ hr
  intro y hy
  have smooth : (⟨τ,y⟩ : F.SpaceTime) ∈ P.originalSelectedSmoothLocus full hH σ := by
    apply within
    refine closure_mono ?_ hy
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,h⟩ := mem_iUnion.mp x.property
    obtain ⟨ht,h⟩ := mem_iUnion.mp h
    obtain ⟨hn,p,hit⟩ := mem_iUnion.mp h
    have eqn : (K j).lim.slice ⟨τ,interior_subset ht⟩ p = e x := by
      exact congrArg (SliceManifold.toSlice (F := F) τ.2) hit
    exact ⟨K j,p,interior_subset ht,eqn,lt_of_not_ge fun low =>
      hx (zero j p (interior_subset ht) x eqn low)⟩
  obtain ⟨j,p,ht,hit⟩ := covers _ smooth
  rw [show range e = _ from P.original_atlas_slice_range σ K τ dim]
  refine mem_iUnion.mpr ⟨⟨j,ht⟩,p,?_⟩
  exact eq_of_heq (SpaceTime.mk.inj hit).2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
