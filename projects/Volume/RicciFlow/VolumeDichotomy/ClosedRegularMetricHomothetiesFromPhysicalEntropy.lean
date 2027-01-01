/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGlobalRegularFiberPullbackMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularActionFromProportionalEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicSpatialHomothety

/-! # Homotheties on the full regular slices from proportional-age entropy -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- Proportional-age pointed entropy comparison gives the characteristic
diffeomorphisms on every pair of regular clock fibers, with the metric
scaled by the ratio of the two physical ages. -/
theorem original_regular_metric_homotheties_of_proportional_entropy
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
    :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let S := P.originalOpenPairs none
    let A := range fun j => (K j).lim
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let data := P.original_strict_past_setting full cc
    let hC := data.hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential S (data.ordConnected_times none) A n W
    let τ := CoveredSpacetime.clock (A := RegularChart.toRegularPartChart '' A) (n := n)
    let point (x : X) := P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint x).val
    (∀ (s : S.times) (t : S.times) (before : s < t) (y : S.flow.Slice t),
      S.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
    ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s n
      ∀ (e : (s : Iio (0 : ℝ)) → V s → X)
        (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (e s x) = (x.val : S.flow.regularPart))
        (_ : ∀ s, range (e s) = {z | τ z = s}),
        (∀ (x : X) (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 →
          ∀ q ∈ maximalIntegralCurveInterval Z x,
          let y := maximalIntegralCurve Z x q
          ∀ (prior : (1+θ)*τ x < (point x).time) (later : (1+θ)*τ y < (point y).time),
          ambientPointedNashBefore Q full (point x) ⟨(1+θ)*τ x,prior⟩ ≤
            ambientPointedNashBefore Q full (point y) ⟨(1+θ)*τ y,later⟩) →
        ∃ D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n, 𝓡 n⟯ V t,
          (∀ s t x, e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ)-s)) ∧
          (∀ r s t x, D s t (D r s x) = D r t x) ∧
          ∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
            ((SliceManifold.metric S.flow t n).restrictOpen (V t)) (D s t) =
            scaleMetric ((-(t : ℝ)) / (-(s : ℝ)))
              (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
              ((SliceManifold.metric S.flow s n).restrictOpen (V s)) := by
  intro cc S A n X J data hC F τ point mass G prod Z V e native fiber entropy
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  obtain ⟨D,hit,comp⟩ := P.original_regular_characteristic_maps_of_proportional_entropy
    hdim full pole conc h17 hthree hε good W anchor polePoint σ mono stable K cover mass
    G prod e native fiber entropy
  refine ⟨D,hit,comp,?_⟩
  intro s t
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hC.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth S (data.ordConnected_times none)
    A n hC inter_subset_left W
  have smooth := CoveredSpacetime.contMDiff_characteristic compat G sf
  have unit := CoveredSpacetime.characteristic_clock_derivative compat G prod F
  apply P.original_global_regular_fiber_pullback_metric σ K hC n s t s.2 t.2
    (e s) (native s) (e t) (native t) G prod Z smooth (D s t) (hit s t)
  apply P.original_maximal_characteristic_scales_vertical_metric full cc hε good σ mono K W
    G prod Z smooth unit
  intro φ hφ hn z
  exact SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward compat G prod
    φ.toRegularPartChart (mem_image_of_mem _ hφ) hn sf z

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
