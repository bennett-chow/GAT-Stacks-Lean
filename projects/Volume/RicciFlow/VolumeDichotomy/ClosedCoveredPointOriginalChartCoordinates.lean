/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetime
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius

/-! # Original chart representatives of every point in the covered regular spacetime -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- A covered point has coordinates in one of the prescribed limit charts at
its own physical time. The represented spacetime point is literally unchanged. -/
theorem covered_native_point_has_original_chart_coordinates
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    ∀ z : CoveredRegularSpacetime F (range fun i => (K i).lim) n,
      ∃ j, ∃ x : (K j).lim.Carrier, ∃ t : (K j).lim.times,
        (K j).lim.toSpaceTime (x, t) = (CoveredRegularSpacetime.nativePoint z).val := by
  intro F z
  obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, _, ⟨⟨x, t⟩, hit⟩⟩ := CoveredSpacetime.exists_mem_range z
  exact ⟨j, x, ⟨t, t.property.1⟩, congrArg Subtype.val hit⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
