/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # The physical metric on the original strict-past atlas -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A single row threshold works at all times of the member. On every open
subdomain the physical slice map is an injective local diffeomorphism and
pulls the ordinary source metric back to the actual stage metric. -/
theorem original_strict_past_physical_pullback_metric (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ t ∈ K.lim.times, ∃ ht : t ∈ (K.chart i).times,
        ∀ (W : Opens K.lim.Carrier) [Nonempty W],
          let e (x : W) : N := ((K.chart i).slice ⟨t, ht⟩ (K.toCarrier i x.val)).val
          ∃ hd : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ e, Function.Injective e ∧
            localPullMetric (P.metric (σ i) t) e hd =
              (localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W := by
  filter_upwards [K.eventually_embedding] with i hi
  refine ⟨hi.2.2, ?_⟩
  intro t hlim
  let ht := hi.1 hlim
  have hin := (K.chart i).times_subset ht
  have hth : t < h := hin.1.2
  have hlow : -((P.depth (σ i) : ℝ) + 1) < t := hin.1.1
  refine ⟨ht, ?_⟩
  intro W _ e
  let φ := P.liftOriginalOpenSourceChart (σ i) (K.chart i)
  let τ := closedActualSliceCoordinates hh (P.depth (σ i)) (P.metric (σ i)) (P.ricciFlow (σ i))
    (P.pole (σ i)) φ ⟨t, ht⟩ hth
  have hdim := closedActualSliceChart_dim_eq hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t,ht⟩ hth hlow
    (K.toCarrier i (Classical.choice (inferInstance : Nonempty W)).val)
  have hτ : IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ τ :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
      (closedActualSliceCoordinates_localDiffeomorph _ _ _ _ _ _ _ _ hdim)
  have hmetric : localPullMetric (P.metric (σ i) t) τ hτ = φ.metric t := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner]
    exact (closedActualSliceCoordinates_smooth_metric hh (P.depth (σ i)) (P.metric (σ i))
      (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t, ht⟩ hth hdim).2 y v w
  let incl := (Subtype.val : W → K.lim.Carrier)
  let hc := isLocalDiffeomorph_comp hi.2.2 (isLocalDiffeomorph_subtype_val W)
  let hd := isLocalDiffeomorph_comp hτ hc
  have hinj := (closedActualSliceCoordinates_openEmbedding hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t,ht⟩ hth hlow).injective
  refine ⟨hd, hinj.comp (hi.2.1.comp Subtype.val_injective), ?_⟩
  change localPullMetric (P.metric (σ i) t) (τ ∘ (K.toCarrier i ∘ incl)) hd = _
  calc
    _ = localPullMetric (localPullMetric (P.metric (σ i) t) τ hτ) (K.toCarrier i ∘ incl) hc :=
      (localPullMetric_comp (P.metric (σ i) t) τ (K.toCarrier i ∘ incl) hτ hc hd).symm
    _ = localPullMetric ((K.chart i).metric t) (K.toCarrier i ∘ incl) hc :=
      congrArg (fun m => localPullMetric m (K.toCarrier i ∘ incl) hc) hmetric
    _ = localPullMetric (localPullMetric ((K.chart i).metric t) (K.toCarrier i) hi.2.2)
        incl (isLocalDiffeomorph_subtype_val W) :=
      (localPullMetric_comp ((K.chart i).metric t) (K.toCarrier i) incl hi.2.2
        (isLocalDiffeomorph_subtype_val W) hc).symm
    _ = _ := localPullMetric_subtype_val _ W

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
