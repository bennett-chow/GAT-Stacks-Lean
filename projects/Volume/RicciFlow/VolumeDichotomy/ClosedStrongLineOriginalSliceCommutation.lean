/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowDirectionalHeatAction
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveKernelCore
import RicciFlow.VolumeDichotomy.ClosedStrongLineTwoChartHeatLimits

/-! # The compact-test commutation law at an original later regular pole -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
open ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

set_option maxHeartbeats 800000 in
-- The source metric, kernel, and signed field are evaluated on one composed row map.
open Classical in
/-- On prescribed earlier and later embeddings, the integral of the signed
test derivative against the actual limit kernel equals the observed limit
of the later signed directional derivative. Neighborhood mass at the later
pole is derived from the distinguished probability. -/
theorem closedStrongLine_original_regular_pole_heat_commutation
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s < d) (hd : d < h) (L : ℝ)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let D (n : ℕ) (t : ℝ) (w : N → ℝ) (x : N) :=
      (g n t).inner x (gradientFun (g n t) (y n 0 t) x) (gradientFun (g n t) w x)
    let P (n : ℕ) := kernelEvolution (g n) (K n) s
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h - 1) h (p n),
    let S := X.closedNoncollapsedPresentation hh g hg p L hN
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ (s₀ : ℕ → ℕ) (hs₀ : StrictMono s₀),
    let P' := S.subsequence s₀ hs₀.tendsto_atTop
    ∀ {a b : ℝ}, b ≤ h →
    (∀ o, (restrictFamily P'.poleRows (Ioo a b) o).times = Ioo a b) →
    ∀ (σ : ℕ → ℕ), StrictMono σ →
    ∀ (K : ConvergenceChart (fun o => restrictFamily P'.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P'.poleRows) P'.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅),
    let R (o : Option ℕ) := restrictFamily P'.poleRows (Ioo a b) (o.map σ)
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => P'.metric i s)
          (P'.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (B : ConvergenceChart (fun o => restrictFamily P'.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := P'.poleRows) P'.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅) (w' : B.lim.Carrier) (hd₁ : d ∈ interior B.lim.times),
          let η : (R none).times := ⟨d, B.lim.times_subset (interior_subset hd₁)⟩
          let ν := ((R none).conjugate.probability η : Measure ((R none).flow.Slice η))
          ∀ c' : RegularSliceComparison (B.lim.metric d) w' (fun i => P'.metric i d)
              (P'.sliceKernel d) (fun A => ν.real (B.lim.slice ⟨d,interior_subset hd₁⟩ '' A)),
            c'.seq = c.seq →
            (∀ i, ∃ hi : d ∈ (B.chart (θ i)).times, ∀ y : c'.domain,
              c'.embed i y = ((B.chart (θ i)).slice ⟨d,hi⟩ (B.toCarrier (θ i) y.val)).val) →
            ∀ {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          d ∈ Ioo l r →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (a₀ u : c.domain → ℝ),
          let Y i := y (X.seq (s₀ (c.seq i))) 0 s
          ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ a₀ → HasCompactSupport a₀ →
          ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ u →
          (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i)) →
          (∀ x : c.domain, MapCInfConvergenceOnCompacts (extChartAt (𝓡 K.lim.dim) x).target
            (fun i => scalarOnE (I := 𝓡 K.lim.dim) x (Y i ∘ c.embed i))
            (scalarOnE (I := 𝓡 K.lim.dim) x u)) →
          let m := (K.lim.metric s).restrictOpen c.domain
          let U (x : c'.domain) := ∫ z in tsupport a₀, (R none).flow.regularPartHeatKernel
            (B.lim.toSpaceTime (x.val, ⟨d,interior_subset hd₁⟩))
            (K.lim.toSpaceTime (z.val, ⟨s,interior_subset hs⟩)) *
              m.inner z (gradientFun m u z) (gradientFun m a₀ z)
              ∂regularChartOpenVolume K.lim s c.domain
          ∀ V : c'.domain → ℝ, ContinuousAt V ⟨w',c'.contains⟩ →
            TendstoLocallyUniformly (fun i x => let n := X.seq (s₀ (c'.seq i))
              D n d (P n ((c.embed i).extend a₀ 0) d) (c'.embed i x)) V atTop →
            U ⟨w',c'.contains⟩ = V ⟨w',c'.contains⟩ := by
  classical
  intro H D P hN S hy s₀ hs₀ P' a b hbh htimes σ hσ K R θ hθ hs w τ μ c hseq he
    B w' hd₁ η ν c' hseq' he' l₀ r₀ l r hl hr hlr hsl hrh hdt hwide a₀ u Y
    ha hcompact hu hY hj m U V hVc hright
  let mass (T : Set B.lim.Carrier) := ν.real (B.lim.slice ⟨d,interior_subset hd₁⟩ '' T)
  let c₂ : RegularSliceComparison (B.lim.metric d) w' (fun n => S.metric n d)
      (S.sliceKernel d) mass := {
    domain := c'.domain
    contains := c'.contains
    seq := s₀ ∘ c'.seq
    strict := hs₀.comp c'.strict
    embed := c'.embed
    localDiffeo := c'.localDiffeo
    injective := c'.injective
    metric := c'.metric
    compactMass := c'.compactMass }
  have hleft : IsLeftAccumulationTime (R none).times d := by
    have hbnd : d ∈ Ioo a b := (htimes none).le (B.lim.times_subset (interior_subset hd₁))
    exact isLeftAccumulationTime_of_Ioo_subset hbnd.1 (fun t ht => (htimes none).ge
      ⟨ht.1, ht.2.trans hbnd.2⟩)
  have hm := ClosedNoncollapsedLimitPresentation.positive_chart_neighborhood (R none) B.lim
    ⟨d,interior_subset hd₁⟩ hleft w'
  have hhx := P'.original_window_directional_heat_on_prescribed_slices hbh htimes σ hσ K
    θ hθ s hs w c hseq he B w' d hd₁ c' hseq' he' hl hr hlr hsl hrh hdt hwide
    a₀ u Y ha hcompact hu hY hj
  have hmetric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (S.metric (c₂.seq i) s) (c.embed i) (c.localDiffeo i)) m m := by
    change MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P'.metric (c'.seq i) s) (c.embed i) (c.localDiffeo i)) m m
    rw [hseq']
    exact c.metric
  apply closedStrongLine_two_chart_heat_limits_eq hh g hg p hlim y hsd.le hd L X hN hy
    (B.lim.metric d) w' mass c₂ hm m c.embed c.localDiffeo c.injective hmetric
    a₀ ha hcompact U V hhx.1.continuousAt hVc _ hright
  dsimp only [c₂, Function.comp_apply, D, P, H]
  simpa only [hseq'] using! hhx.2

end RicciFlow.VolumeDichotomy
