/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # The slice domain of a prescribed original convergence atlas -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- All slice points supplied by the specified charts at an interior time. -/
def originalAtlasSliceDomain (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (t : ℝ) (n : ℕ) :
    Opens (SliceManifold (P.originalOpenPairs none).flow t n) :=
  ⟨⋃ (j : ι) (ht : t ∈ interior (K j).lim.times) (hn : (K j).lim.dim = n),
    range ((K j).lim.toSliceManifold
      ⟨interior_subset ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩ hn),
    isOpen_iUnion fun j => isOpen_iUnion fun _ht => isOpen_iUnion fun hn =>
      (K j).lim.isOpen_range_toSliceManifold _ hn⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
