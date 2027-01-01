/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermOnAnOpenChartInterval

/-! # The open spacetime region covered by the prescribed original comparison charts -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual spacetime points in the interior of a prescribed convergence chart
on this extraction. The definition uses the original comparison maps. -/
def physicalConvergenceChartLocus (a b : ℝ) (σ : ℕ → ℕ) :
    Set (restrictFamily P.poleRows (Ioo a b) none).flow.regularPart :=
  {z | ∃ (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (v : K.lim.Carrier) (q : K.lim.openTimes),
      (q : ℝ) ∈ interior K.lim.times ∧ K.lim.toRegularPartChart (v,q) = z}

/-- The covered region is open in the original Hausdorff regular part. Only
actual interior chart times enter the product neighborhoods. -/
theorem isOpen_physicalConvergenceChartLocus (a b : ℝ) (σ : ℕ → ℕ) :
    IsOpen (P.physicalConvergenceChartLocus a b σ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨K,x,t,ht,rfl⟩
  let A : Set (K.lim.Carrier × K.lim.openTimes) := {p | (p.2 : ℝ) ∈ interior K.lim.times}
  have op : IsOpen A := isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd)
  have hood := (K.lim.toRegularPartChart.isOpenEmbedding.isOpenMap A op).mem_nhds
    (show K.lim.toRegularPartChart (x,t) ∈ K.lim.toRegularPartChart '' A from ⟨(x,t),ht,rfl⟩)
  apply Filter.mem_of_superset hood
  rintro _ ⟨⟨v,q⟩,hq,rfl⟩
  exact ⟨K,v,q,hq,rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
