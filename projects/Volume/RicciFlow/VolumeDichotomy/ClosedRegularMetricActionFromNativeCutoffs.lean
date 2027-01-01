/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMetricHomothetiesFromPrescribedNativeLaws
import RicciFlow.VolumeDichotomy.ClosedOriginalAllNegativeTimeSurvivalFromNativeCutoffs
import RicciFlow.VolumeDichotomy.ClosedAllPairsNativeLawBeforePointwiseContinuation
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # The original regular metric action from the actual cutoffs and the two-point heat law -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry MeasureTheory
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

attribute [local instance] borelOf

set_option maxHeartbeats 1500000 in
-- The conull cutoff trajectories and the fiber homotheties must agree on the original time-product metric.
/-- On the stable original atlas of full heat mass, the native cutoff theorem produces a single
time-product metric. Its characteristic gives the smooth maps between every pair of regular
fibers, with exact physical metric scaling. No common-law or survival assumption is needed. -/
theorem original_regular_metric_action_from_native_cutoffs
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (radius : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) (σ ∘ κ) =
        P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ)
    {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ j, ∃ y : (K j).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z)
    (image : (⋃ i,range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let A : Set R.flow.RegularChart := range fun j => (K j).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (bamlerHn n) :=
      IsHConcentrated.restrict Q.flow
        (show Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) from
          dim.symm ▸ conc)
        inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let V (s : Iio (0 : ℝ)) : Opens (SliceManifold R.flow s n) :=
      P.originalAtlasSliceDomain σ K s n
    (∀ (s t : R.times) (before : s < t) (y : R.flow.Slice t),
      R.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
    let time (s : Iio (0 : ℝ)) : R.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let native (s : Iio (0 : ℝ)) (x : V s) := SliceManifold.toSlice (F := R.flow) (time s).2 x.val
    (∀ s, (R.conjugate.probability (time s) : Measure _) (range (native s)) = 1) →
    ∃ (G : SmoothRiemannianMetric J X)
      (e : (s : Iio (0 : ℝ)) → V s → X) (m : Iio (0 : ℝ) → Measure X),
      CoveredSpacetime.HasTimeProductMetric G ∧
      (∀ s, Topology.IsClosedEmbedding (e s)) ∧
      (∀ s z, CoveredRegularSpacetime.nativePoint (e s z) = (z.val : R.flow.regularPart)) ∧
      (∀ s, range (e s) = {z | CoveredSpacetime.clock z = s}) ∧
      (∀ s, IsProbabilityMeasure (m s)) ∧
      (∀ s, ((R.conjugate.probability (time s) : Measure _).comap (native s)).map (e s) = m s) ∧
      let Z := CoveredSpacetime.characteristic G F
      let Vr (a : R.times) := P.originalAtlasSliceDomain σ K a n
      let er (a : R.times) : Vr a → X := e ⟨a,a.2.1⟩
      (∀ s t : Iio (0 : ℝ), (m t).map (fun x => maximalIntegralCurve Z x ((s : ℝ)-t)) =
        m s) ∧
      (∀ s : Iio (0 : ℝ), ∀ᵐ x ∂m s, ∀ t : Iio (0 : ℝ),
        (t : ℝ)-s ∈ maximalIntegralCurveInterval Z x) ∧
      (∀ s t : R.times, HasPrescribedNativeMaximalCommonLaw R n Vr er Z s t) ∧
        ∃ D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t,
          (∀ s t x,e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ)-s)) ∧
          (∀ r s t x,D s t (D r s x) = D r t x) ∧
          ∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
            ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
            scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
              (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
              ((SliceManifold.metric R.flow s n).restrictOpen (V s)) := by
  intro R ord n A X J c F V kernels time native mass
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let h17 := radius.toUnitSplitStatic
  let three := radius.toClosedPastThreeSplitUnitRegularity
  obtain ⟨_,G,_,prod,smooth,unit,survive⟩ :=
    P.original_all_negative_characteristics_of_native_cutoffs dim full pole conc h17 three
      vanish good W anchor polePoint σ mono stable K cover
  choose e m closed point fiber prob _ _ mapped using fun s : Iio (0 : ℝ) =>
    P.exists_covered_distinguished_probability_on_physical_slice full σ K c (time s) n (mass s)
  have answer := survive e m closed point prob mapped
  refine ⟨G,e,m,prod,closed,point,fiber,prob,mapped,?_⟩
  intro Z Vr er
  let past (a : R.times) : Iio (0 : ℝ) := ⟨a,a.2.1⟩
  let μ (a : R.times) := m (past a)
  have common := P.original_prescribed_native_common_laws_before_continuation
    full σ K c n er μ (fun s => closed (past s)) (fun s => point (past s))
    (fun s => prob (past s)) (fun s => mapped (past s)) Z smooth unit
    (fun s a => answer.1 (past a) (past s))
    (fun s => ((answer.2 (past s)).1).mono fun _ h a => h (past a))
  refine ⟨answer.1,fun s => (answer.2 s).1,common,?_⟩
  exact P.original_regular_metric_homotheties_from_prescribed_native_laws dim full pole conc
    h17 three vanish good W anchor polePoint σ mono stable K cover image kernels G prod
    e point fiber (fun _ _ _ _ _ => common _ _)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
