/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularPointsOnSelectedAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain

/-! # Covering each whole native slice by one original comparison atlas -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A common comparison atlas covering regular spacetime poles exhausts the native
slice manifold at every strict-past time. The rows, chart maps, and dimension stay fixed. -/
theorem original_atlas_slice_domain_eq_top_of_cover
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ (φ : (P.originalOpenPairs none).flow.RegularChart) (t : φ.times),
      t.val ∈ φ.openTimes → ∀ q : φ.Carrier,
      ∃ j, ∃ w : (K j).lim.Carrier, ∃ hi : t.val ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (w,⟨t,interior_subset hi⟩) = φ.toSpaceTime (q,t)) (t : ℝ) :
    P.originalAtlasSliceDomain σ K t (Module.finrank ℝ E) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨φ,⟨atTime,dimen⟩,q,rfl⟩ := x.exists_eq_toSliceManifold
  obtain ⟨j,y,ht,hit⟩ := cover φ ⟨t,atTime.1⟩ atTime q
  have dim := P.original_strict_past_chart_dimension σ (K j) (interior_subset ht) y
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨dim,y,?_⟩⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hit

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
