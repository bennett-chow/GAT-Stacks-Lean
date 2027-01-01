/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalChartWorldlines
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMetric

/-! # The actual fixed spatial maps of an original ancient chart

Every time in the band uses one physical map into the original closed
manifold, including in the pullback of the evolving metric. The maps are
the original prescribed comparisons evaluated at the left endpoint.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On every compact time band the later stage maps are fixed in ordinary
spatial coordinates. Their pulled metrics are the prescribed chart metrics
on every open subdomain and at every time of the band. -/
theorem original_strict_past_fixed_physical_maps_on_band
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {a b : ℝ} (hab : a ≤ b) (band : Icc a b ⊆ interior K.lim.times) :
    ∀ᶠ i in atTop, ∃ (admit : Icc a b ⊆ (K.chart i).times)
      (he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i)),
      let e (x : K.lim.Carrier) : N :=
        ((K.chart i).slice ⟨a, admit (left_mem_Icc.mpr hab)⟩ (K.toCarrier i x)).val
      (∀ (t : Icc a b) (x : K.lim.Carrier),
        ((K.chart i).slice ⟨t, admit t.2⟩ (K.toCarrier i x)).val = e x) ∧
      ∀ (W : Opens K.lim.Carrier) [Nonempty W],
        let φ := e ∘ (Subtype.val : W → K.lim.Carrier)
        ∃ d : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ φ, Function.Injective φ ∧
          ∀ t ∈ Icc a b, localPullMetric (P.metric (σ i) t) φ d =
            (localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W := by
  filter_upwards [K.eventually_embedding, P.original_strict_past_physical_pullback_metric σ K]
    with i embed geom
  obtain ⟨he, metric⟩ := geom
  let admit : Icc a b ⊆ (K.chart i).times := fun _ ht => embed.1 (interior_subset (band ht))
  have openTimes : Icc a b ⊆ (K.chart i).openTimes := fun t ht =>
    ⟨admit ht, mem_nhdsWithin_of_mem_nhds (mem_of_superset
      (mem_interior_iff_mem_nhds.mp (band ht)) embed.1)⟩
  let T := (P.originalOpenPairs (some (σ i))).times
  have T_eq : T = Ioo (-((P.depth (σ i) : ℝ) + 1)) h := P.originalOpenPairs_times full _
  have left (s : ℝ) (hs : s ∈ T) : ∃ v ∈ T, v < s := by
    obtain ⟨v, hv, vs⟩ := exists_between (T_eq.le hs).1
    exact ⟨v, T_eq.ge ⟨hv, vs.trans (T_eq.le hs).2⟩, vs⟩
  refine ⟨admit, he, ?_⟩
  intro e
  have same (t : Icc a b) (x : K.lim.Carrier) :
      ((K.chart i).slice ⟨t, admit t.2⟩ (K.toCarrier i x)).val = e x :=
    closed_original_window_regular_chart_worldline hh (P.depth (σ i)) (P.metric (σ i))
      (P.ricciFlow (σ i)) (P.pole (σ i)) inter_subset_right
      ((P.original_strict_past_setting full hH).ordConnected_times (some (σ i)))
      left (fun t ht => (T_eq.le ht).2) (K.chart i) openTimes (K.toCarrier i x) t
        ⟨a, left_mem_Icc.mpr hab⟩
  refine ⟨same, ?_⟩
  intro W _ φ
  obtain ⟨_, domain⟩ := metric a (interior_subset (band (left_mem_Icc.mpr hab)))
  obtain ⟨d, inj, _⟩ := domain W
  refine ⟨d, inj, ?_⟩
  intro t ht
  obtain ⟨_, domain'⟩ := metric t (interior_subset (band ht))
  obtain ⟨d', _, pull⟩ := domain' W
  have agree : (fun x : W => ((K.chart i).slice ⟨t, admit ht⟩ (K.toCarrier i x.val)).val) = φ :=
    funext fun x => same ⟨t, ht⟩ x.val
  simpa only [agree] using pull

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
