/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyFromClosedRadii
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothFromActualEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalAmbientRadiusLimsup

/-! # Identification of the prescribed four-dimensional regular chart locus -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On an original covering atlas of full transition mass at every earlier time,
the selected charts cover precisely the native four-dimensional spacetime stratum.
This is pointwise, including poles that are exceptional for slice measures. -/
theorem original_cover_iff_native_local_dimension (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (terminal : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (mono : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z) :
    let S := P.originalOpenPairs none
    (∀ (s t : S.times) (st : s < t) (x : S.flow.Slice t),
      S.flow.kernel s t st.le x (⋃ i : {j // (s : ℝ) ∈ interior (K j).lim.times},
        range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)) = 1) →
    ∀ z : S.flow.SpaceTime, S.flow.HasLocalDimension z 4 ↔
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z := by
  intro S mass z
  obtain ⟨ε,pos,criterion⟩ := exists_original_smooth_locus_threshold_of_actual_potential_mean E N
  constructor
  · rintro ⟨φ,hd,neigh,⟨p,t⟩,rfl⟩
    obtain ⟨s,st,mean⟩ := closedRegularChartEntropyReference_of_closed_radii E N h17 hthree
      dim full terminal conc P ε pos φ p t ⟨t.2,neigh⟩ hd
    apply cover _ (criterion P full (dim.symm ▸ conc) terminal σ mono K s _ st
      (mass s _ st _) ?_)
    simpa only [dim,Nat.cast_ofNat,show (4 : ℝ)/2 = 2 by norm_num] using mean
  · rintro ⟨j,y,ht,eq⟩
    refine ⟨(K j).lim,(P.original_strict_past_chart_dimension σ (K j) (interior_subset ht) y).trans
      dim,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht),⟨y,_⟩,eq⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
