/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAgeOneActionOnThePrescribedCharacteristics
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeSolitonConsumerFromAllNegativeCutoffs
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # The full physical metric and heat action on the selected original atlas -/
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

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

set_option maxHeartbeats 1800000 in
-- The construction identifies the completed action on the same atlas and original kernel laws.
/-- Starting with the closed almost-selfsimilar rows and their actual atlas masses, construct
one normalized action for both the distance homotheties and the true heat transition.
Its original characteristic maps have the physical pullback metric on every regular fiber. -/
theorem original_normalized_soliton_action_from_prescribed_closed_data
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (future : Q.flow.IsFutureContinuous) (radius : BamlerCurvatureRadiusStatement E N)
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
    let n : ℕ := 4
    let A : Set R.flow.RegularChart := range fun j => (K j).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (bamlerHn n) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let V (s : Iio (0 : ℝ)) : Opens (SliceManifold R.flow s n) :=
      P.originalAtlasSliceDomain σ K s n
    (∀ (s t : R.times) (before : s < t) (y : R.flow.Slice t),
      R.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
    (∀ s : R.times, (R.conjugate.probability s : Measure _)
      (range fun x : V ⟨s,s.2.1⟩ => SliceManifold.toSlice (F := R.flow) s.2 x.val) = 1) →
    let T := Q.times ∩ Iio (0 : ℝ)
    let past (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
    let S := tangentNegativeFlow Q
    let base : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let i (s : T) (v : V (past s)) : S.Slice s :=
      SliceManifold.toSlice (F := R.flow) (show (s : ℝ) ∈ R.times from ⟨s.2.2,s.2.1⟩) v.val
    ∃ (G : SmoothRiemannianMetric J X) (e : (s : Iio (0 : ℝ)) → V s → X),
      CoveredSpacetime.HasTimeProductMetric G ∧
      (∀ s, Topology.IsClosedEmbedding (e s)) ∧
      (∀ s v, CoveredRegularSpacetime.nativePoint (e s v) = (v.val : R.flow.regularPart)) ∧
      let Z := CoveredSpacetime.characteristic G F
      ∃ (hT : IsSolitonTimes T)
        (A : SolitonModel hT S (tangentNegativeConjugate Q) (NormalizedSlice hT S base))
        (D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t),
        (∀ s t y, e t (D s t y) = maximalIntegralCurve Z (e s y) ((t : ℝ)-s)) ∧
        (∀ r s t x, D s t (D r s x) = D r t x) ∧
        (∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
          ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
          scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
            (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
            ((SliceManifold.metric R.flow s n).restrictOpen (V s))) ∧
        ∀ s t y, A.phiInv t (A.phi s (i s y)) = i t (D (past s) (past t) y) := by
  intro R ord n charts X J c F V kernels mass T past S base i
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let h17 := radius.toUnitSplitStatic
  let three := radius.toClosedPastThreeSplitUnitRegularity
  obtain ⟨_,G,_,prod,_,_,supply⟩ :=
    P.original_native_soliton_consumer_of_all_negative_cutoffs dim full pole conc h17 three
      vanish good W anchor polePoint σ mono stable K cover σ mono image
  let time (t : Iio (0 : ℝ)) : R.times := ⟨t,t.2,full.ge (mem_Iic.mpr t.2.le)⟩
  choose e m closed point fiber prob _ _ mapped using fun t : Iio (0 : ℝ) =>
    P.exists_covered_distinguished_probability_on_physical_slice full σ K c (time t) n (mass _)
  let liftLaw (t : Iio (0 : ℝ)) (space : MeasurableSpace (V t)) : Measure X :=
    @Measure.map (V t) X space _ (e t) (@Measure.comap (V t) _ space _
      (fun y => SliceManifold.toSlice (F := R.flow) (time t).2 y.val)
      (R.conjugate.probability (time t)))
  have nativeLaw (t : Iio (0 : ℝ)) :
      liftLaw t ((borel (SliceManifold R.flow t n)).comap Subtype.val) = m t := by
    have induced : borel (V t) = (borel (SliceManifold R.flow t n)).comap
        (Subtype.val : V t → SliceManifold R.flow t n) := borel_comap
    rw [← induced]
    exact mapped t
  obtain ⟨answer,family⟩ := supply e m closed point prob nativeLaw
  obtain ⟨_,_,_,_,_,_,_,_,_,realize⟩ := family
  refine ⟨G,e,prod,closed,point,?_⟩
  let act := P.original_completed_slice_action_for_the_four_dimensional_characteristic
    dim full pole conc future h17 three vanish good W anchor polePoint σ mono stable K cover image
  exact P.original_normalized_action_on_the_prescribed_characteristics full σ K W act conc
    kernels mass G prod e closed point fiber (fun s => m ⟨s,s.2.1⟩)
    (fun s => prob ⟨s,s.2.1⟩) (fun s => nativeLaw ⟨s,s.2.1⟩)
    (fun s a => answer.1 ⟨a,a.2.1⟩ ⟨s,s.2.1⟩)
    (fun s => ((answer.2 ⟨s,s.2.1⟩).1).mono fun _ hx a => hx ⟨a,a.2.1⟩)
    realize

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
