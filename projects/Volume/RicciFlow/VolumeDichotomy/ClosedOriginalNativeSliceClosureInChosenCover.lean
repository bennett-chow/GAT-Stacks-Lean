/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalHighRadiusSliceClosure
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetime
import RicciFlow.VolumeDichotomy.ClosedRegularSliceProjectionToPhysicalMetric

/-! # The native fixed-slice closure of the high original radius stays in the chosen cover -/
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

/-- Every native regular point of the selected smooth locus lies in the actual
covered spacetime of the given charts and of the source dimension. -/
theorem selected_smooth_point_mem_covered_native_range
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (covers : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ, ∃ i, ∃ w : (K i).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) :
    let F := (P.originalOpenPairs none).flow
    let A := range (fun i => (K i).lim)
    ∀ x : F.regularPart, x.val ∈ P.originalSelectedSmoothLocus full conc σ →
      x ∈ range (CoveredRegularSpacetime.nativePoint :
        CoveredRegularSpacetime F A (Module.finrank ℝ E) → F.regularPart) := by
  intro F A x hx
  obtain ⟨i,w,ht,hit⟩ := covers x.val hx
  let t := (x.val.time : ℝ)
  have time : t ∈ interior (P.originalOpenPairs none).times :=
    interior_mono (K i).lim.times_subset ht
  have op : t ∈ (K i).lim.openTimes :=
    ⟨interior_subset ht,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  have atP : (K i).lim.toRegularPartChart (w,⟨t,op⟩) = x := Subtype.ext hit
  refine ⟨⟨x,time,(K i).lim.toRegularPartChart,?_,?_,⟨_,atP⟩⟩,rfl⟩
  · exact mem_image_of_mem _ (mem_range_self i)
  · exact P.original_strict_past_chart_dimension σ (K i) (interior_subset ht) w

/-- The closure in the native regular time slice of any set of points above a
common original radius floor still lands in the chosen spacetime atlas. The
metric-flow and native regular slice topologies are related by the actual
continuous slice projection. -/
theorem native_slice_closure_high_radius_mem_covered
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice 0) (σ : ℕ → ℕ) (mono : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full conc (σ ∘ κ) = P.originalSelectedSmoothLocus full conc σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (covers : ∀ z ∈ P.originalSelectedSmoothLocus full conc σ, ∃ i, ∃ w : (K i).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z)
    (t : (P.originalOpenPairs none).times) {l : ℝ} (lp : 0 < l) :
    let F := (P.originalOpenPairs none).flow
    let A := P.original_strict_past_setting full conc
    let M := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∀ T : Set (M.slice t), (∀ y ∈ T, ∃ i, ∃ x : (K i).lim.Carrier,
      ∃ qt : (t : ℝ) ∈ (K i).lim.times, (K i).lim.toSpaceTime (x, ⟨t, qt⟩) = y.val.val ∧
        ENNReal.ofReal l < P.originalAncientChartRadius σ (K i) t x) →
      ∀ y ∈ closure T, y.val ∈ range (CoveredRegularSpacetime.nativePoint :
        CoveredRegularSpacetime F (range fun i => (K i).lim) (Module.finrank ℝ E) → F.regularPart)
        := by
  intro F A M T high y hcl
  obtain ⟨f,cont,same⟩ := exists_continuous_regular_slice_projection (A.ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none) (A.regularPartsCompatible' none) t
  have bound := P.original_smooth_locus_contains_high_radius_slice_closure full conc pole
    σ mono stable t lp
  apply P.selected_smooth_point_mem_covered_native_range full conc σ K covers y.val
  rw [← same y]
  apply bound
  apply (closure_mono ?_) ((image_closure_subset_closure_image cont) ⟨y, hcl, rfl⟩)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨j,x,qt,hit,pos⟩ := high u hu
  exact ⟨K j,x,qt,eq_of_heq (SpaceTime.mk.inj (hit.trans (same u).symm)).2,pos⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
