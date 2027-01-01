/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit

/-! # The ambient image of the prescribed original atlas on one slice -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At the model dimension the image of the whole physical slice domain
equals the union of the actual chart images at that time. -/
theorem original_atlas_slice_range (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (τ : (P.originalOpenPairs none).times) {n : ℕ} (dim : Module.finrank ℝ E = n) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K τ n
    let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
    range e = ⋃ j : {i // τ.val ∈ interior (K i).lim.times},
      range ((K j.val).lim.slice ⟨τ, interior_subset j.property⟩) := by
  intro F V e
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨j,h⟩ := mem_iUnion.mp x.property
    obtain ⟨ht,h⟩ := mem_iUnion.mp h
    obtain ⟨hn,p,hit⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨⟨j,ht⟩,p,?_⟩
    exact congrArg (SliceManifold.toSlice (F := F) τ.2) hit
  · intro hy
    obtain ⟨j,p,rfl⟩ := mem_iUnion.mp hy
    have hn := (P.original_strict_past_chart_dimension σ (K j.val)
      (interior_subset j.property) p).trans dim
    let ht : τ.val ∈ (K j.val).lim.openTimes := ⟨interior_subset j.property,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp j.property)⟩
    let z := (K j.val).lim.toSliceManifold ht hn p
    have hz : z ∈ V := mem_iUnion.mpr ⟨j.val,mem_iUnion.mpr ⟨j.property,
      mem_iUnion.mpr ⟨hn,p,rfl⟩⟩⟩
    exact ⟨⟨z,hz⟩, SliceManifold.toSlice_toSliceManifold τ.2 _ ht hn p⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
