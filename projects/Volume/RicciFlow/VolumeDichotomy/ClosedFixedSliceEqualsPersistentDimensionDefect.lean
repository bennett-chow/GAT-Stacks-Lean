/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoverEqualsNativeRegularStratum
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularDimension

/-! # The persistent singular set equals the defect on each individual slice -/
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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- When the prescribed model action carries chart fibers along the native regular
maps, a failure of spacetime dimension four at a single time is equivalent to
persistent failure on the whole reference band. All model points are included. -/
theorem original_fixed_slice_defect_eq_persistent_defect (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (mono : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let a (s : Iio (0 : ℝ)) : S.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let q (s : Iio (0 : ℝ)) : T := ⟨s,(a s).2.2,s.2⟩
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s 4
    let e (s : Iio (0 : ℝ)) (x : V s) := SliceManifold.toSlice (F := S.flow) (a s).2 x.val
    (∀ (s t : S.times) (st : s < t) (x : S.flow.Slice t),
      S.flow.kernel s t st.le x (⋃ i : {j // (s : ℝ) ∈ interior (K j).lim.times},
        range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)) = 1) →
    ∀ {hT : IsSolitonTimes T} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (A : SolitonModel hT (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
      (D : (s t : Iio (0 : ℝ)) → V s → V t),
      (∀ s t y, A.phiInv (q t) (A.phi (q s) (e s y)) = e t (D s t y)) →
      ∀ s : Iio (0 : ℝ),
        {x : X | ¬ (closedLimitStrictPast Q full).HasLocalDimension ⟨s,A.phiInv (q s) x⟩ 4} =
        {x : X | ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) →
          ¬ (closedLimitStrictPast Q full).HasLocalDimension ⟨t,A.phiInv (q t) x⟩ 4} := by
  intro T S a q V e mass hT X met measurable borel A D hit s
  have allCharts := P.original_cover_iff_native_local_dimension dim full terminal conc h17 hthree
    σ mono K cover mass
  have time : S.times = Iio 0 := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := time.symm ▸ ordConnected_Iio
  have openTimes : IsOpen S.times := time.symm ▸ isOpen_Iio
  have left (t : Iio (0 : ℝ)) : IsLeftAccumulationTime (Iio (0 : ℝ)) t :=
    isLeftAccumulationTime_of_Ioo_subset (a := (t : ℝ)-1) (by linarith)
      (fun z hz => hz.2.trans t.2)
  have leftS (t : S.times) : IsLeftAccumulationTime S.times t :=
    isLeftAccumulationTime_of_Ioo_subset (a := (t : ℝ)-1) (by linarith)
      (fun z hz => time.ge (hz.2.trans (time.le t.2)))
  have characterize (t : Iio (0 : ℝ)) (y : (closedLimitStrictPast Q full).Slice t) :
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t,y⟩ 4 ↔ y ∈ range (e t) := by
    have same := (hasLocalDimension_restrict_iff (F := Q.flow)
      (show Iio (0 : ℝ) ⊆ Q.times from Iio_subset_Iic_self.trans full.ge)
      ordConnected_Iio (isOpen_Iio.preimage continuous_subtype_val) left ⟨t,y⟩ 4).trans
      (hasLocalDimension_restrict_iff (F := Q.flow) inter_subset_right
        ord (openTimes.preimage continuous_subtype_val)
        leftS ⟨a t,y⟩ 4).symm
    refine same.trans ((allCharts ⟨a t,y⟩).trans ?_)
    have im : range (e t) = _ := P.original_atlas_slice_range σ K (a t) dim
    rw [im]
    constructor
    · rintro ⟨i,z,ht,agree⟩
      exact mem_iUnion.mpr ⟨⟨i,ht⟩,z,eq_of_heq (SpaceTime.mk.inj agree).2⟩
    · rintro hy
      obtain ⟨j,z,eq⟩ := mem_iUnion.mp hy
      exact ⟨j.val,z,j.property,congrArg (fun y => (⟨a t,y⟩ : S.flow.SpaceTime)) eq⟩
  have propagate (s t : Iio (0 : ℝ)) (x : X)
      (hs : (closedLimitStrictPast Q full).HasLocalDimension ⟨s,A.phiInv (q s) x⟩ 4) :
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t,A.phiInv (q t) x⟩ 4 := by
    obtain ⟨y,hey⟩ := (characterize s _).mp hs
    apply (characterize t _).mpr
    refine ⟨D s t y,?_⟩
    rw [← hit,hey,A.phi_phiInv]
  ext x
  constructor
  · intro absent t _ regular
    exact absent (propagate t s x regular)
  · intro absent regular
    let t : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
    exact absent t (by norm_num [t]) (propagate s t x regular)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
