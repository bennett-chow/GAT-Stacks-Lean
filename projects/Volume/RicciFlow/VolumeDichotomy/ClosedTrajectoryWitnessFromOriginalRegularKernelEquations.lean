/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFullTrajectoryWitnessFromAffineDrift
import RicciFlow.VolumeDichotomy.ClosedPointedChartFromActualRegularKernelEquations
import RicciFlow.VolumeDichotomy.ClosedOnePersistentDefectOnAllCoordinateSlices
import RicciFlow.VolumeDichotomy.ClosedUnitSolitonPotentialInActionCoordinates
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits

/-! # The trajectory witness from the two original equations on the regular overlap -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory Bamler.SmoothFlow Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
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

/-- On one coherent action the affine drift produces both the cubic defect and
the smooth distinguished unit potential. The original bounded forward tests
and terminal probability tests away from that defect suffice for the native
regularity of all metric-regular orbits, at every negative time. -/
theorem original_regular_trajectory_witness_of_native_kernel_equations
    (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (reg : BamlerCurvatureRadiusStatement E N) {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let atTime (s : Iio (0 : ℝ)) : S.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let q (s : Iio (0 : ℝ)) : T := ⟨s,(atTime s).2.2,s.2⟩
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s 4
    let e (s : Iio (0 : ℝ)) (x : V s) := SliceManifold.toSlice (F := S.flow) (atTime s).2 x.val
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
      (∀ (bad : Set X) (pot : X → ℝ), IsClosed bad → Continuous pot →
        (∀ s : S.times, A.phiInv ⟨s,s.2.2,s.2.1⟩ ⁻¹' (range
          (SliceManifold.toSlice (F := S.flow) (n := 4) s.2))ᶜ = bad) →
        (∀ z : SliceManifold S.flow (atTime ⟨-1,by norm_num⟩) 4,
          pot (A.phi (q ⟨-1,by norm_num⟩) (SliceManifold.toSlice (F := S.flow)
          (n := 4) (atTime ⟨-1,by norm_num⟩).2 z)) =
            distinguishedUnitPotential (Q := Q) 4 full
              (SliceManifold.toSlice (F := S.flow) (atTime ⟨-1,by norm_num⟩).2 z)) →
        ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X),
          IsOpenEmbedding j → (∀ p : M.M, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
            edist (j x) (j y) = riemannianEDistOf M.metric x y) →
          ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (pot ∘ j) →
          HasRegularSolitonKernelEquations A bad M j (pot ∘ j)) →
      ∃ B : ClosedLimitSolitonTrajectories Q, ∀ (s : Q.times) (hs : (s : ℝ) < 0),
        ∀ x : B.space, IsMetricRegularPoint 4 x →
          Q.flow.IsRegularPoint ⟨s,B.action.phiInv ⟨s,s.2,hs⟩ x⟩ := by
  intro T S atTime q V e mass hT X met measurable borel A D hit o a b ha hb drift localHeat
  let h17 := reg.toUnitSplitStatic
  let three := reg.toClosedPastThreeSplitUnitRegularity
  let base : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  have bounds (k : ℕ) : ∃ B : ℝ≥0, ∀ (s t : T) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ (univ : Set X),
      (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
        (B * NNReal.sqrt (Real.toNNReal ((t : ℝ)-s)) : ℝ≥0∞) := by
    let c : ℝ≥0 := ⟨a+b*k,by positivity⟩
    refine ⟨c,?_⟩
    intro s t st hs ht x hx
    have rad : dist o x ≤ k := (dist_comm o x).trans_le (le_of_lt hx.1)
    have step := mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left rad hb) a) (Real.sqrt_nonneg ((t : ℝ)-s))
    apply ((drift s t st hs ht x).trans (ENNReal.ofReal_mono step)).trans_eq
    change ENNReal.ofReal ((c : ℝ) * Real.sqrt ((t : ℝ)-s)) = _
    rw [ENNReal.ofReal_mul c.coe_nonneg,ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal,Real.coe_sqrt,Real.coe_toNNReal _ (sub_nonneg.mpr st)]
  obtain ⟨bad,closed,tubes,defect⟩ := P.original_common_closed_cubic_defect dim full terminal
    conc reg σ mono K cover mass A D hit o univ dense_univ bounds
  have physical := P.original_physical_native_deletion_cubic_tubes dim full terminal conc h17
    three σ mono K cover mass A D hit o univ dense_univ bounds base
  obtain ⟨pot,cont,calibrated,model⟩ := P.original_unit_soliton_potential_in_action_coordinates
    dim full terminal conc future reg vanish good W anchor A o physical
  apply P.original_exists_regular_soliton_trajectories_of_affine_drift_and_one_chart dim full
    terminal conc h17 three σ mono K cover mass A D hit o a b ha hb drift
  rintro x ⟨M,j,hj,hx,distances⟩
  obtain ⟨smooth,sol⟩ := model M j hj distances
  have chart := P.original_pointed_chart_time_from_regular_soliton_kernel_equations dim full
    terminal conc reg vanish good A o a b ha hb drift bad closed tubes defect M j hj distances
    pot smooth sol (localHeat bad pot closed cont defect calibrated M j hj distances smooth)
  simpa only [hx] using chart

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
