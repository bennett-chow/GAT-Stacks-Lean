/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence

/-! # The smooth locus on a subsequence of the prescribed closed flows

Reindexing the convergence atlas and reindexing the closed presentation use
different dependent families. At each selected source index, both have the same
points, backward kernels, comparison embeddings and regular chart bounds.
-/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

theorem originalOpenPairs_nontrivial (full : Q.times = Iic h) (o : Option ℕ) :
    (P.originalOpenPairs o).times.Nontrivial := by
  rw [P.originalOpenPairs_times full]
  cases o with
  | none => exact (Iio_infinite h).nontrivial
  | some k =>
    apply (Ioo_infinite _).nontrivial
    have := Nat.cast_nonneg (α := ℝ) (P.depth k)
    linarith

/-- The native smooth-convergence locus on the full ancient strict past of
this exact presentation. -/
def originalOpenSmoothLocus (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) :
    Set (P.originalOpenPairs none).flow.SpaceTime :=
  let S := P.original_strict_past_setting full hH
  smoothSet P.originalOpenComparison ∅ S.ordConnected_times
    (P.originalOpenPairs_nontrivial full) S.regularPartsCompatible'

/-- The native smooth locus on a selection of the original comparison maps.
The selected index is explicit in each source row and comparison embedding. -/
def originalSelectedSmoothLocus (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) (σ : ℕ → ℕ) :
    Set (P.originalOpenPairs none).flow.SpaceTime :=
  let S := P.original_strict_past_setting full hH
  smoothSet (P := fun o => P.originalOpenPairs (o.map σ))
    (P.originalOpenComparison.reindex (Option.map σ)) ∅
    (fun o => S.ordConnected_times (o.map σ))
    (fun o => P.originalOpenPairs_nontrivial full (o.map σ))
    (fun o => S.regularPartsCompatible' (o.map σ))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
