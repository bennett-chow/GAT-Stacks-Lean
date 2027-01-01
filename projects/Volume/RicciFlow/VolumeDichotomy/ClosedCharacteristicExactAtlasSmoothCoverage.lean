/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalAtlasWithSmoothImage
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeCoverage

/-! # Every covered point of the exact original atlas keeps its smooth witness -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry Bamler.SmoothFlow
open RicciFlow.Geometry
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Exact image equality, retained from the actual smooth comparison-atlas
producer, supplies the smooth witness at every covered point, including
points reached after arbitrary characteristic chart changes. -/
theorem original_exact_atlas_covered_native_points_smooth_on_selected_presentation
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ κ : ℕ → ℕ) (monoσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map (σ ∘ κ)))
      (P.originalOpenComparison.reindex (Option.map (σ ∘ κ))) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) = P.originalSelectedSmoothLocus full conc σ)
    (z : CoveredRegularSpacetime (P.originalOpenPairs none).flow
      (range fun i => (K i).lim) (Module.finrank ℝ E)) :
    let native : (Q.restrict (Iio_subset_Iic_self (a := h))).flow.SpaceTime :=
      (CoveredRegularSpacetime.nativePoint z).val
    native ∈ (P.subsequence σ monoσ.tendsto_atTop).originalOpenSmoothLocus full conc := by
  intro native
  apply P.originalSelectedSmoothLocus_mem_subsequence full conc σ monoσ
  rw [← image]
  obtain ⟨φ,⟨i,rfl⟩,hn,p,rfl⟩ :=
    CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  exact mem_iUnion.mpr ⟨i,⟨(p.2,⟨p.1,(interior_subset p.1.property).1⟩),rfl⟩⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
