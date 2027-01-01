/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPhysicalMetric
import RicciFlow.VolumeDichotomy.ClosedPhysicalChartWorldlines
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Fixed physical maps on a bounded original comparison window -/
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

/-- On every compact time band the later stage maps are fixed in ordinary
spatial coordinates. Their pulled metrics are the prescribed chart metrics
on every open subdomain and at every time of the band. -/
theorem original_window_fixed_physical_maps_on_band
    {l u : ℝ} (huh : u ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo l u) o).times = Ioo l u)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo l u) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo l u)).reindex
        (Option.map σ)) ∅)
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
  filter_upwards [K.eventually_embedding,
    P.original_window_physical_pullback_metric huh htimes σ hσ K]
    with i embed geom
  obtain ⟨he, metric⟩ := geom
  let admit : Icc a b ⊆ (K.chart i).times := fun _ ht => embed.1 (interior_subset (band ht))
  have openTimes : Icc a b ⊆ (K.chart i).openTimes := fun t ht =>
    ⟨admit ht, mem_nhdsWithin_of_mem_nhds (mem_of_superset
      (mem_interior_iff_mem_nhds.mp (band ht)) embed.1)⟩
  let T := (restrictFamily P.poleRows (Ioo l u) (some (σ i))).times
  have T_eq : T = Ioo l u := htimes _
  have left (s : ℝ) (hs : s ∈ T) : ∃ v ∈ T, v < s := by
    obtain ⟨v,hv,vs⟩ := exists_between (T_eq.le hs).1
    exact ⟨v,T_eq.ge ⟨hv,vs.trans (T_eq.le hs).2⟩,vs⟩
  refine ⟨admit, he, ?_⟩
  intro e
  have same (t : Icc a b) (x : K.lim.Carrier) :
      ((K.chart i).slice ⟨t, admit t.2⟩ (K.toCarrier i x)).val = e x :=
    closed_original_window_regular_chart_worldline hh (P.depth (σ i)) (P.metric (σ i))
      (P.ricciFlow (σ i)) (P.pole (σ i)) (W := T) inter_subset_right
      (show T.OrdConnected by rw [T_eq]; exact ordConnected_Ioo)
      left (fun t ht => (T_eq.le ht).2.trans_le huh) (K.chart i) openTimes (K.toCarrier i x) t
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
