/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTrajectoryWitnessFromOriginalRegularKernelEquations
import RicciFlow.VolumeDichotomy.ClosedAffineDriftOfTheCoherentRegularAction
import RicciFlow.VolumeDichotomy.ClosedCalibratedCharacteristicNativeData

/-! # From the coherent native action to the regular trajectory witness -/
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

set_option maxHeartbeats 1600000 in
-- The native field and completed model use definitionally identical physical time fibers.
/-- The same calibrated characteristic gives the affine moment and the native fiber
identifications in the trajectory witness. Full mass of the original unit fiber supplies
the dense set of orbits for the moment estimate. -/
theorem original_regular_trajectory_witness_of_coherent_native_action
    (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (reg : BamlerCurvatureRadiusStatement E N) {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ i, ∃ y : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
    (image : (⋃ i, range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let atTime (s : Iio (0 : ℝ)) : S.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let q (s : Iio (0 : ℝ)) : T := ⟨s,(atTime s).2.2,s.2⟩
    let n := Module.finrank ℝ E
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let cc := (P.original_strict_past_setting full (dim.symm ▸ conc)).hConcentrated none
    letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated cc
    let ord := (P.original_strict_past_setting full (dim.symm ▸ conc)).ordConnected_times none
    let F := coveredDistinguishedPotential S ord charts n W
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s n
    let i (s : Iio (0 : ℝ)) (y : V s) := SliceManifold.toSlice (F := S.flow) (atTime s).2 y.val
    (∀ (s t : S.times) (st : s < t) (x : S.flow.Slice t),
      S.flow.kernel s t st.le x (⋃ i : {j // (s : ℝ) ∈ interior (K j).lim.times},
        range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)) = 1) →
    ∀ {hT : IsSolitonTimes T} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (A : SolitonModel hT (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
      (o : X) (G : SmoothRiemannianMetric J Y), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      ∀ (e : (s : Iio (0 : ℝ)) → V s → Y),
      (∀ s y, CoveredRegularSpacetime.nativePoint (e s y) = (y.val : S.flow.regularPart)) →
      ∀ (D : (s t : Iio (0 : ℝ)) → V s → V t),
      (∀ s t y, e t (D s t y) = maximalIntegralCurve Z (e s y) ((t : ℝ)-s)) →
      (∀ s t y, A.phiInv (q t) (A.phi (q s) (i s y)) = i t (D s t y)) →
      (S.conjugate.probability (atTime ⟨-1,by norm_num⟩) : Measure _)
        (range (i ⟨-1,by norm_num⟩)) = 1 →
      (∀ (bad : Set X) (pot : X → ℝ), IsClosed bad → Continuous pot →
        (∀ s : S.times, A.phiInv ⟨s,s.2.2,s.2.1⟩ ⁻¹' (range
          (SliceManifold.toSlice (F := S.flow) (n := 4) s.2))ᶜ = bad) →
        (∀ z : SliceManifold S.flow (atTime ⟨-1,by norm_num⟩) 4,
          pot (A.phi (q ⟨-1,by norm_num⟩) (SliceManifold.toSlice (F := S.flow)
          (n := 4) (atTime ⟨-1,by norm_num⟩).2 z)) =
            distinguishedUnitPotential (Q := Q) 4 full
              (SliceManifold.toSlice (F := S.flow) (atTime ⟨-1,by norm_num⟩).2 z)) →
        ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X),
          Topology.IsOpenEmbedding j → (∀ p : M.M, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
            edist (j x) (j y) = riemannianEDistOf M.metric x y) →
          ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (pot ∘ j) →
          HasRegularSolitonKernelEquations A bad M j (pot ∘ j)) →
      ∃ B : ClosedLimitSolitonTrajectories Q, ∀ (s : Q.times) (hs : (s : ℝ) < 0),
        ∀ x : B.space, IsMetricRegularPoint 4 x →
          Q.flow.IsRegularPoint ⟨s,B.action.phiInv ⟨s,s.2,hs⟩ x⟩ := by
  intro T S atTime q n charts Y J cc ord F V i kernels hT X met measurable borel A o G prod
    Z e point D endpoint hit mass localHeat
  let : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated cc
  let b : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let past (t : T) : Iio (0 : ℝ) := ⟨t,t.2.2⟩
  let μ : Measure (S.flow.Slice (atTime b)) := S.conjugate.probability (atTime b)
  let : IsProbabilityMeasure μ := (S.conjugate.probability (atTime b)).property
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr
    (S.fullSupport (atTime b))
  have op : IsOpen (range (i b)) :=
    ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := S.flow)
      (atTime b).2 (NeZero.ne n)).comp (V b).isOpenEmbedding').isOpen_range
  have dense : DenseRange (i b) :=
    μ.dense_of_ae ((mem_ae_iff_prob_eq_one op.measurableSet).mpr mass)
  let t := q b
  have onto : Surjective (A.phi t) := fun y => ⟨A.phiInv t y,A.phi_phiInv t y⟩
  have positive : 0 < (solitonScale t : ℝ) := NNReal.coe_pos.mpr (solitonScale_pos t.2.2)
  have cont : LipschitzWith (solitonScale t)⁻¹ (A.phi t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_inv,A.dist_eq t x y,inv_mul_cancel_left₀ positive.ne']
  have root : DenseRange (A.phi t ∘ i b) := onto.denseRange.comp dense cont.continuous
  obtain ⟨smooth,unit,field⟩ := covered_time_product_characteristic_native_data
    S ord inter_subset_left charts n cc W G prod
  obtain ⟨a,ha,moment⟩ := P.original_affine_drift_from_coherent_covered_fibers dim conc terminal
    future reg.toUnitSplitStatic reg.toClosedPastThreeSplitUnitRegularity vanish good W anchor
    complete sep full A o σ id mono K image (fun t => e (past t)) (fun t => point (past t))
    Z smooth unit field (fun t => D b (past t)) (fun t => endpoint b (past t))
    (fun t => hit b (past t)) root
  let matched (k : ℕ) : Prop :=
    let Vk (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s k
    let native (s : Iio (0 : ℝ)) (y : Vk s) :=
      SliceManifold.toSlice (F := S.flow) (atTime s).2 y.val
    ∃ move : (s t : Iio (0 : ℝ)) → Vk s → Vk t, ∀ s t y,
      A.phiInv (q t) (A.phi (q s) (native s y)) = native t (move s t y)
  have fromFiber : matched n := ⟨D,hit⟩
  obtain ⟨move,orbits⟩ := Eq.mp (congrArg matched dim) fromFiber
  exact P.original_regular_trajectory_witness_of_native_kernel_equations dim full terminal conc
    future reg vanish good W anchor σ mono K cover kernels A move orbits o a 16 ha (by norm_num)
    moment localHeat

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
