/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularTrajectoryFromTheCoherentNativeAction

/-! # Trajectory regularity for the same physical four-dimensional characteristic -/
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

/-- On these particular original rows, the canonical physical action and the two kernel
equations imply regularity of every metric-regular negative-time orbit. The index records
the dimension of the native characteristic domain. The conclusion uses dimension four. -/
def RegularTrajectoryConsumerOnNativeFibers
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (W : ℝ)
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (n : ℕ) : Prop :=
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let atTime (s : Iio (0 : ℝ)) : S.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let q (s : Iio (0 : ℝ)) : T := ⟨s,(atTime s).2.2,s.2⟩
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
          Q.flow.IsRegularPoint ⟨s,B.action.phiInv ⟨s,s.2,hs⟩ x⟩

set_option maxHeartbeats 1200000 in
-- The whole trajectory consumer transports along the equality of the model dimensions.
/-- Feed the native heat construction at dimension four directly into the regularity proof,
transporting the entire statement before choosing the metric or the characteristic. -/
theorem original_regular_trajectory_consumer_on_four_dimensional_fibers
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
    P.RegularTrajectoryConsumerOnNativeFibers dim full conc W σ K 4 := by
  let goal := P.RegularTrajectoryConsumerOnNativeFibers dim full conc W σ K
  have atRank : goal (Module.finrank ℝ E) :=
    P.original_regular_trajectory_witness_of_coherent_native_action dim full terminal conc
      future reg vanish good W anchor complete sep σ mono K cover image
  exact Eq.mp (congrArg goal dim) atRank

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
