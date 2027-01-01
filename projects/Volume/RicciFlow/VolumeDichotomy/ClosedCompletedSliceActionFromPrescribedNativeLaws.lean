/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMetricHomothetiesFromPrescribedNativeLaws
import RicciFlow.VolumeDichotomy.ClosedCompleteMetricActionOnTangentTimes

/-! # Completed distance homotheties follow the prescribed native trajectories -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology TopologicalSpace MeasureTheory
open DifferentialGeometry RicciFlow.Geometry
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

private theorem complete_slice_maps_at_dimension
    (n : ℕ) (index : n = 4)
    (full : Q.times = Iic 0) (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) (σ ∘ κ) =
        P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ j, ∃ y : (K j).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z) :
    let F := (P.originalOpenPairs none).flow
    let τ (s : Iio (0 : ℝ)) : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s n
    let g (s : Iio (0 : ℝ)) := (SliceManifold.metric F s n).restrictOpen (V s)
    let e (s : Iio (0 : ℝ)) (x : V s) : Q.flow.Slice (τ s) :=
      SliceManifold.toSlice (F := F) (show (s : ℝ) ∈ (P.originalOpenPairs none).times from
        ⟨s.2,(τ s).2⟩) x.val
    (∀ s : Iio (0 : ℝ), (Q.conjugate.probability (τ s) : Measure _) (range (e s)) = 1) →
    ∀ (D : (s t : Iio (0 : ℝ)) → (V s) ≃ₘ⟮𝓡 n, 𝓡 n⟯ (V t)),
      (∀ s t, Diffeomorph.pullbackMetricCross (g t) (D s t) =
        scaleMetric ((-(t : ℝ)) / (-(s : ℝ))) (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
          (g s)) →
      (∀ r s t x, D s t (D r s x) = D r t x) →
      let T := Q.times ∩ Iio (0 : ℝ)
      let a (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
      let R := tangentNegativeFlow Q
      ∃ Φ : (s t : T) → R.Slice s ≃ R.Slice t,
        (∀ s t x, Φ s t (e (a s) x) = e (a t) (D (a s) (a t) x)) ∧
        (∀ s t x y, dist (Φ s t x) (Φ s t y) =
          ((solitonScale t : ℝ) / solitonScale s) * dist x y) ∧
        (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
        (∀ s x, Φ s s x = x) ∧ ∀ s t, (Φ s t).symm = Φ t s := by
  subst n
  exact P.original_complete_tangent_slice_maps_of_regular_metric_scaling full dim pole conc
    future h17 hthree σ mono K stable cover

set_option maxHeartbeats 1500000 in
-- The completed maps and the original maximal characteristics have definitionally equal native fibers.
/-- The complete slice homothety agrees with any prescribed regular endpoint of the
original maximal characteristic. The same sample laws yield the regular map, its metric
scaling, and the identification of that endpoint after taking the metric completion. -/
theorem original_completed_slice_action_from_prescribed_native_laws
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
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
    (∀ s : R.times, (R.conjugate.probability s : Measure _)
      (range fun x : V ⟨s,s.2.1⟩ => SliceManifold.toSlice (F := R.flow) s.2 x.val) = 1) →
    ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      ∀ (e : (s : Iio (0 : ℝ)) → V s → X)
        (_ : ∀ s, IsClosedEmbedding (e s))
        (_ : ∀ s z, CoveredRegularSpacetime.nativePoint (e s z) = (z.val : R.flow.regularPart))
        (_ : ∀ s,range (e s) = {z | CoveredSpacetime.clock z = s}),
        let Vr (a : R.times) : Opens (SliceManifold R.flow a n) :=
          P.originalAtlasSliceDomain σ K a n
        let er (a : R.times) : Vr a → X := e ⟨a,a.property.1⟩
        (∀ a b : R.times, HasPrescribedNativeMaximalCommonLaw R n Vr er Z a b) →
        let T := Q.times ∩ Iio (0 : ℝ)
        let past (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
        let native (s : T) (v : V (past s)) : (tangentNegativeFlow Q).Slice s :=
          SliceManifold.toSlice (F := R.flow) (show (s : ℝ) ∈ R.times from ⟨s.2.2,s.2.1⟩) v.val
        ∃ (D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t)
          (Φ : (s t : T) → (tangentNegativeFlow Q).Slice s ≃ (tangentNegativeFlow Q).Slice t),
          (∀ s t x, e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ) - s)) ∧
          (∀ r s t x, D s t (D r s x) = D r t x) ∧
          (∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
            ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
            scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
              (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
              ((SliceManifold.metric R.flow s n).restrictOpen (V s))) ∧
          (∀ s t x, Φ s t (native s x) = native t (D (past s) (past t) x)) ∧
          (∀ s t x y, e (past t) y = maximalIntegralCurve Z (e (past s) x) ((t : ℝ) - s) →
            Φ s t (native s x) = native t y) ∧
          (∀ s t x y, dist (Φ s t x) (Φ s t y) =
            ((solitonScale t : ℝ) / solitonScale s) * dist x y) ∧
          (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
          (∀ s x, Φ s s x = x) ∧ ∀ s t, (Φ s t).symm = Φ t s := by
  intro R ord n A X J c F V kernels mass G prod Z e closed point fiber Vr er common T past native
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  obtain ⟨D, endpoint, comp, metric⟩ :=
    P.original_regular_metric_homotheties_from_prescribed_native_laws dim full pole conc
      h17 hthree vanish good W anchor polePoint σ mono stable K cover image kernels G prod
      e point fiber (fun _ _ _ _ _ => common _ _)
  obtain ⟨Φ, hit, distances, compose, diag, inv⟩ :=
    complete_slice_maps_at_dimension P n dim full dim pole conc future h17 hthree σ mono K
      stable cover (fun s => mass ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩) D metric comp
  refine ⟨D, Φ, endpoint, comp, metric, hit, ?_, distances, compose, diag, inv⟩
  intro s t x y eqn
  exact (hit s t x).trans (congrArg (native t)
    ((closed (past t)).injective ((endpoint (past s) (past t) x).trans eqn.symm)))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
