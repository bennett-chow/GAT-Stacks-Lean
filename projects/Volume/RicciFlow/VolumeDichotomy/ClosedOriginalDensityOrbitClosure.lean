/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothDensityEndpoint

/-! # Closure of density-preserving pole sets in the original atlas

A single earlier time at the reference pole suffices for every point of the
closure. The smoothness criterion and the covering atlas use the same rows.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V

/-- For any set of poles with the same earlier density law and a reference
pole above the entropy threshold, its ambient closure lies in the prescribed
regular atlas at the pole time. In particular this applies to the image of a
bounded segment of a maximal signed trajectory. -/
theorem exists_original_threshold_for_closure_of_density_preserving_poles
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (_ : Q.HasSingletonSlice h) (σ : ℕ → ℕ), StrictMono σ → ∀ {ι : Type*}
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (_cover : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
        ∃ j, ∃ y : (K j).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z)
      (s t : (P.originalOpenPairs none).times) (before : s < t),
      let F := (P.originalOpenPairs none).flow
      let n := Module.finrank ℝ E
      let V := P.originalAtlasSliceDomain σ K s n
      let e := SliceManifold.toSlice (F := F) (n := n) s.2 ∘ (Subtype.val : V → _)
      let μ (z : F.Slice t) := F.kernel s t before.le z
      let k (z : F.Slice t) (x : F.Slice s) := F.regularPartHeatKernel ⟨t,z⟩ ⟨s,x⟩
      let A := (n : ℝ)/2 * Real.log (4 * Real.pi * ((t : ℝ) - s.val))
      ∀ (q : F.Slice t) (D : Set (F.Slice t)),
        μ q (range e) = 1 → (∀ z ∈ closure D, μ z (range e) = 1) →
        (∀ z ∈ D, ((μ z).comap e).map (k z ∘ e) = ((μ q).comap e).map (k q ∘ e)) →
        -ε/2 ≤ (∫ y, -Real.log (k q y) - A ∂μ q) - (n : ℝ)/2 →
        let W := P.originalAtlasSliceDomain σ K t n
        closure D ⊆
          range (SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : W → _)) := by
  obtain ⟨ε,hε,regular⟩ := exists_original_smooth_locus_threshold_at_density_law_endpoint E N
  refine ⟨ε,hε,?_⟩
  intro h L hh Q P full conc pole σ hσ ι K cover s t before F n V e μ k A q D mq fullD law hi W z hz
  obtain ⟨ys,inside,cv⟩ := mem_closure_iff_seq_limit.mp hz
  have smooth := regular P full conc pole σ hσ K s t before q z ys cv mq (fullD z hz)
    (fun j => law _ (inside j)) hi
  obtain ⟨j,y,ht,hit⟩ := cover _ smooth
  change z ∈ range (fun x : W => SliceManifold.toSlice (F := F) t.2 x.val)
  rw [show range (fun x : W => SliceManifold.toSlice (F := F) t.2 x.val) = _ from
    P.original_atlas_slice_range σ K t rfl]
  refine mem_iUnion.mpr ⟨⟨j,ht⟩,y,?_⟩
  simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq] at hit
  exact hit.2

end RicciFlow.VolumeDichotomy
