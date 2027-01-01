/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTrajectoryRegularityFromOneNativeTime
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits

/-! # The trajectory witness from a first moment and a chart at one physical age -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory Bamler.SmoothFlow Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] ClosedLimitSolitonTrajectories.metric
  ClosedLimitSolitonTrajectories.measurable ClosedLimitSolitonTrajectories.borel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A global affine first-moment bound and a native chart at one band time per
metric-regular orbit supply the exact witness required by the closed tangent
geometry theorem. The chosen action, center and original transition kernels are
retained throughout. -/
theorem original_exists_regular_soliton_trajectories_of_affine_drift_and_one_chart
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
      ∀ (o : X) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∀ (s t : T) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) →
        ∀ x : X, (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st
          (A.phiInv t x)) ≤ ENNReal.ofReal ((a+b*dist o x) * Real.sqrt ((t : ℝ)-s))) →
      (∀ x : X, IsMetricRegularPoint 4 x → ∃ r : Iio (0 : ℝ),
        (r : ℝ) ∈ Icc (-2) (-1) ∧
        (closedLimitStrictPast Q full).HasLocalDimension ⟨r,A.phiInv (q r) x⟩ 4) →
      ∃ B : ClosedLimitSolitonTrajectories Q, ∀ (s : Q.times) (hs : (s : ℝ) < 0),
        ∀ x : B.space, IsMetricRegularPoint 4 x →
          Q.flow.IsRegularPoint ⟨s,B.action.phiInv ⟨s,s.2,hs⟩ x⟩ := by
  intro T S atTime q V e mass hT X met measurable borel A D hit o a b ha hb drift charts
  let B : ClosedLimitSolitonTrajectories Q := {
    times := hT
    space := X
    action := A
    center := o
    trajectorySet := univ
    dense := dense_univ
    drift := by
      intro k
      let c : ℝ≥0 := ⟨a+b*k,by positivity⟩
      refine ⟨c,?_⟩
      intro s t st hs ht x hx
      have radius : dist x o < k := hx.1
      have rad : dist o x ≤ k := (dist_comm o x).trans_le radius.le
      have bound := drift s t st hs ht x
      have step := mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left rad hb) a) (Real.sqrt_nonneg ((t : ℝ)-s))
      apply (bound.trans (ENNReal.ofReal_mono step)).trans_eq
      change ENNReal.ofReal ((c : ℝ) * Real.sqrt ((t : ℝ)-s)) = _
      rw [ENNReal.ofReal_mul c.coe_nonneg,ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal,Real.coe_sqrt,Real.coe_toNNReal _ (sub_nonneg.mpr st)] }
  exact ⟨B,P.original_all_negative_times_regular_from_one_four_dimensional_orbit_chart dim full
    terminal conc h17 hthree σ mono K cover mass A D hit charts⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
