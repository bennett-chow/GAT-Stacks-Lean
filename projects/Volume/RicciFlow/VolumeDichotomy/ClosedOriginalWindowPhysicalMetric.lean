/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # The physical source metric on an entire original comparison window -/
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
theorem original_window_physical_pullback_metric {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ t ∈ K.lim.times, ∃ ht : t ∈ (K.chart i).times,
        ∀ (W : Opens K.lim.Carrier) [Nonempty W],
          let e (x : W) : N := ((K.chart i).slice ⟨t, ht⟩ (K.toCarrier i x.val)).val
          ∃ hd : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ e, Function.Injective e ∧
            localPullMetric (P.metric (σ i) t) e hd =
              (localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W := by
  have depth : Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  filter_upwards [K.eventually_embedding, depth.eventually (eventually_gt_atTop (-a))]
    with i hi hdeep
  refine ⟨hi.2.2, ?_⟩
  intro t hlim
  have win : t ∈ Ioo a b := (htimes none).le (K.lim.times_subset hlim)
  let ht := hi.1 hlim
  refine ⟨ht, ?_⟩
  intro W _ e
  let T := restrictFamily P.poleRows (Ioo a b) (some (σ i))
  have hop : IsOpen T.times := (htimes _).symm ▸ isOpen_Ioo
  have hl (s : T.times) : IsLeftAccumulationTime T.times s := by
    have hin : (s : ℝ) ∈ Ioo a b := (htimes _).le s.2
    exact isLeftAccumulationTime_of_Ioo_subset hin.1 (fun q hq =>
      (htimes _).ge ⟨hq.1, hq.2.trans hin.2⟩)
  let φ := (K.chart i).liftTimeRestrictionOfLeftAccumulation
    (F := (P.poleRows (some (σ i))).flow)
    (hJI := show T.times ⊆ (P.poleRows (some (σ i))).times from inter_subset_right)
    (hop.preimage continuous_subtype_val) hl
  have hth := win.2.trans_le hbh
  have hlow : -((P.depth (σ i) : ℝ) + 1) < t := by linarith only [hdeep, win.1]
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
