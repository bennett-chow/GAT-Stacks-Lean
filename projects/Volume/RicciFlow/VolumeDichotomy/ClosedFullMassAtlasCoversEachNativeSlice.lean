/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoverEqualsNativeRegularStratum
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain

/-! # The whole native four-dimensional slice in the prescribed full-mass atlas -/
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

/-- Under the original comparison-atlas coverage and mass hypotheses, each native
four-dimensional slice is covered by charts of that atlas. -/
theorem original_full_mass_atlas_covers_native_slice (dim : Module.finrank ℝ E = 4)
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
    ∀ t : ℝ, P.originalAtlasSliceDomain σ K t 4 = ⊤ := by
  intro S mass t
  have charts := P.original_cover_iff_native_local_dimension dim full terminal conc h17 hthree
    σ mono K cover mass
  apply top_unique
  intro x _
  obtain ⟨φ,⟨atTime,dimen⟩,p,rfl⟩ := x.exists_eq_toSliceManifold
  let z := φ.toSpaceTime (p,⟨t,atTime.1⟩)
  have regular : S.flow.HasLocalDimension z 4 := ⟨φ,dimen,atTime.2,⟨p,_⟩,rfl⟩
  obtain ⟨j,y,ht,hit⟩ := (charts z).mp regular
  have hd := (P.original_strict_past_chart_dimension σ (K j) (interior_subset ht) y).trans dim
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨hd,y,?_⟩⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hit

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
