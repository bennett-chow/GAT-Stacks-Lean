/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFixedSliceEqualsPersistentDimensionDefect

/-! # Recovering all negative times of the actual trajectory regularity consumer -/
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

/-- For a metric-regular model point, a four-dimensional spacetime chart at a single
reference-band time on its physical orbit suffices for the regularity conclusion
at every negative original time. Different model points may use different charts
and different witnessing times on the band. -/
theorem original_all_negative_times_regular_from_one_four_dimensional_orbit_chart
    (dim : Module.finrank ℝ E = 4)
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
      (∀ x : X, IsMetricRegularPoint 4 x → ∃ r : Iio (0 : ℝ),
        (r : ℝ) ∈ Icc (-2) (-1) ∧
        (closedLimitStrictPast Q full).HasLocalDimension ⟨r,A.phiInv (q r) x⟩ 4) →
      ∀ (s : Q.times) (hs : (s : ℝ) < 0) (x : X), IsMetricRegularPoint 4 x →
        Q.flow.IsRegularPoint ⟨s,A.phiInv ⟨s,s.2,hs⟩ x⟩ := by
  intro T S a q V e mass hT X met measurable borel A D hit one s hs x hx
  let t : Iio (0 : ℝ) := ⟨s,hs⟩
  have defect := P.original_fixed_slice_defect_eq_persistent_defect dim full terminal conc
    h17 hthree σ mono K cover mass A D hit t
  obtain ⟨r,band,regular⟩ := one x hx
  have now : (closedLimitStrictPast Q full).HasLocalDimension ⟨t,A.phiInv (q t) x⟩ 4 := by
    by_contra bad
    have member : x ∈ {y : X |
        ¬(closedLimitStrictPast Q full).HasLocalDimension ⟨t,A.phiInv (q t) y⟩ 4} := bad
    rw [defect] at member
    exact member r band regular
  obtain ⟨φ,_,nb,im⟩ := now
  have inner : (closedLimitStrictPast Q full).IsRegularPoint ⟨t,A.phiInv (q t) x⟩ :=
    ⟨φ,nb,im⟩
  exact (isRegularPoint_restrict_iff (F := Q.flow)
    (Iio_subset_Iic_self.trans full.ge) ordConnected_Iio
    (isOpen_Iio.preimage continuous_subtype_val)
    (fun t => isLeftAccumulationTime_of_isOpen isOpen_Iio t.2) _).mp inner

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
