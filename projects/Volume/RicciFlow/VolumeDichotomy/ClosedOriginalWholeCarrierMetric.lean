/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Whole-carrier metric convergence on common original rows -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The entire prescribed spatial map pulls the physical metric back to
the stage metric. One threshold works at every time of this chart. -/
theorem eventually_original_whole_carrier_metric (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∀ t ∈ K.lim.times, ∀ _p : K.lim.Carrier, ∃ ht : t ∈ (K.chart i).times,
      let e (x : K.lim.Carrier) : N := ((K.chart i).slice ⟨t, ht⟩ (K.toCarrier i x)).val
      ∃ hd : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ e, Function.Injective e ∧
        ∀ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
          localPullMetric (P.metric (σ i) t) e hd =
            localPullMetric ((K.chart i).metric t) (K.toCarrier i) he := by
  filter_upwards [K.eventually_embedding] with i hi
  intro t hlim p
  let ht := hi.1 hlim
  have hin := (K.chart i).times_subset ht
  have hth : t < h := hin.1.2
  have hlow : -((P.depth (σ i) : ℝ) + 1) < t := hin.1.1
  refine ⟨ht,?_⟩
  intro e
  let φ := P.liftOriginalOpenSourceChart (σ i) (K.chart i)
  let τ := closedActualSliceCoordinates hh (P.depth (σ i)) (P.metric (σ i)) (P.ricciFlow (σ i))
    (P.pole (σ i)) φ ⟨t, ht⟩ hth
  have hdim := closedActualSliceChart_dim_eq hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t,ht⟩ hth hlow
    (K.toCarrier i p)
  have hτ : IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ τ :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
      (closedActualSliceCoordinates_localDiffeomorph _ _ _ _ _ _ _ _ hdim)
  have hmetric : localPullMetric (P.metric (σ i) t) τ hτ = φ.metric t := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner]
    exact (closedActualSliceCoordinates_smooth_metric hh (P.depth (σ i)) (P.metric (σ i))
      (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t, ht⟩ hth hdim).2 y v w
  have hd := isLocalDiffeomorph_comp hτ hi.2.2
  have hinj := (closedActualSliceCoordinates_openEmbedding hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t,ht⟩ hth hlow).injective
  refine ⟨hd,hinj.comp hi.2.1,?_⟩
  intro he
  change localPullMetric (P.metric (σ i) t) (τ ∘ K.toCarrier i) hd = _
  rw [← localPullMetric_comp _ _ _ hτ he hd,hmetric]
  rfl

/-- All charts of a fixed finite family use the same row threshold. Any
later extraction, on those actual rows, has full spatial metric convergence
on compact sets in the whole limiting carrier. -/
theorem original_whole_metric_on_finite_charts (σ : ℕ → ℕ) {J : Type*} [Finite J]
    (K : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ → (∀ i, off ≤ θ i) →
      ∀ j t (_ : t ∈ (K j).lim.times) (_ : (K j).lim.Carrier),
      ∃ (b : ℕ → (K j).lim.Carrier → N)
        (hd : ∀ i, IsLocalDiffeomorph (𝓡 (K j).lim.dim) 𝓘(ℝ, E) ∞ (b i)),
        (∀ i, Function.Injective (b i)) ∧ (∀ i, ∃ hi : t ∈ ((K j).chart (θ i)).times, ∀ x,
          b i x = (((K j).chart (θ i)).slice ⟨t,hi⟩ ((K j).toCarrier (θ i) x)).val) ∧
        MetricCInfConvergenceOnCompacts (fun i => localPullMetric
          (P.metric (σ (θ i)) t) (b i) (hd i)) ((K j).lim.metric t) ((K j).lim.metric t) := by
  classical
  have late := eventually_all.mpr fun j => P.eventually_original_whole_carrier_metric σ (K j)
  obtain ⟨off,ready⟩ := eventually_atTop.mp late
  refine ⟨off,?_⟩
  intro θ hθ deep j t ht p
  choose hi hd inj eq using fun i => ready (θ i) (deep i) j t ht p
  let b i (x : (K j).lim.Carrier) : N := (((K j).chart (θ i)).slice ⟨t,hi i⟩
    ((K j).toCarrier (θ i) x)).val
  refine ⟨b,hd,inj,fun i => ⟨hi i,fun _ => rfl⟩,?_⟩
  intro S compact m ε pos
  apply eventually_atTop.mp
  have lim := (K j).metric_tendsto S compact t t (by simpa using ht) m ε pos
  filter_upwards [hθ.tendsto_atTop.eventually lim] with i hi
  obtain ⟨he,small⟩ := hi
  rw [eq i he]
  exact small t ⟨le_rfl,le_rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
