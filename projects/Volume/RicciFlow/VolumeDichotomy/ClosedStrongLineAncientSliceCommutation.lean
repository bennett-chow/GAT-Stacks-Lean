/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineTwoChartHeatLimits
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveKernelCore
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalSeedChartFamily
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientKernelSliceJets
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing

/-! # Compact heat commutation across two prescribed strict-past charts -/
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
/-- On every point of the given later comparison domain, the propagated
earlier directional derivative equals the derivative of the actual heat
integral in the later signed direction. The sole field limits specified by
the caller are the signed coordinates on the two slices. -/
theorem closedStrongLine_signed_heat_commutation_on_ancient_slices
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s < d) (hd : d < h) (L : ℝ)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h - 1) h (p n),
    let S := X.closedNoncollapsedPresentation hh g hg p L hN
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ (σ : ℕ → ℕ), StrictMono σ →
    ∀ (K : ConvergenceChart (fun o => S.originalOpenPairs (o.map σ))
      (S.originalOpenComparison.reindex (Option.map σ)) ∅),
    let R (o : Option ℕ) := S.originalOpenPairs (o.map σ)
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => S.metric i s)
          (S.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (B : ConvergenceChart (fun o => S.originalOpenPairs (o.map σ))
          (S.originalOpenComparison.reindex (Option.map σ)) ∅)
          (w' : B.lim.Carrier) (hd₁ : d ∈ interior B.lim.times),
          let η : (R none).times := ⟨d, B.lim.times_subset (interior_subset hd₁)⟩
          let ν := ((R none).conjugate.probability η : Measure ((R none).flow.Slice η))
          ∀ c' : RegularSliceComparison (B.lim.metric d) w' (fun i => S.metric i d)
              (S.sliceKernel d) (fun A => ν.real (B.lim.slice ⟨d,interior_subset hd₁⟩ '' A)),
            c'.seq = c.seq →
            (∀ i, ∃ hi : d ∈ (B.chart (θ i)).times, ∀ y : c'.domain,
              c'.embed i y = ((B.chart (θ i)).slice ⟨d,hi⟩ (B.toCarrier (θ i) y.val)).val) →
            ∀ {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          d ∈ Ioo l r →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (a₀ u : c.domain → ℝ),
          let Y i := y (X.seq (c.seq i)) 0 s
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
          let T (x : c'.domain) := ∫ z in tsupport a₀, (R none).flow.regularPartHeatKernel
            (B.lim.toSpaceTime (x.val, ⟨d,interior_subset hd₁⟩))
            (K.lim.toSpaceTime (z.val, ⟨s,interior_subset hs⟩)) * a₀ z
              ∂regularChartOpenVolume K.lim s c.domain
          let m' := (B.lim.metric d).restrictOpen c'.domain
          let Z i := y (X.seq (c'.seq i)) 0 d
          ∀ v : c'.domain → ℝ, ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ v →
            (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Z i)) →
            (∀ x : c'.domain, MapCInfConvergenceOnCompacts (extChartAt (𝓡 B.lim.dim) x).target
              (fun i => scalarOnE (I := 𝓡 B.lim.dim) x (Z i ∘ c'.embed i))
              (scalarOnE (I := 𝓡 B.lim.dim) x v)) →
            ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ T ∧
              ∀ x : c'.domain, U x = m'.inner x (gradientFun m' v x) (gradientFun m' T x) := by
  classical
  intro H hN S hy σ hσ K R θ hθ hs w τ μ c hseq he
    B w' hd₁ η ν c' hseq' he' l₀ r₀ l r hl hr hlr hsl hrh hdt hwide a₀ u Y
    ha hcompact hu hY hj m U T m' Z v hv hZ hjZ
  let : SigmaCompactSpace c'.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) c'.domain.isOpen)
  have hconst : TendstoLocallyUniformly (fun _ : ℕ => a₀) a₀ atTop := fun V hV _ =>
    ⟨univ, univ_mem, Eventually.of_forall fun _ z _ => refl_mem_uniformity hV⟩
  have heat := S.original_strict_past_heat_slice_jets_on_prescribed_embeddings
    X.allTimes (X.bounds _ Subset.rfl).concentrated σ hσ K θ hθ s hs w c hseq he
    B w' d hd₁ c' hseq' he' hl hr hlr hsl hrh hdt hwide
  obtain ⟨htest,hevol,hjets⟩ := heat (fun _ => a₀) a₀ (tsupport a₀) hcompact
    (Eventually.of_forall fun _ => ha)
    (Eventually.of_forall fun _ _ => image_eq_zero_of_notMem_tsupport) hconst
  refine ⟨htest, ?_⟩
  let P (n : ℕ) := kernelEvolution (g n) (H n) s
  let row i := X.seq (c'.seq i)
  let f (i : ℕ) := P (row i) ((c.embed i).extend a₀ 0) d
  let fields (j : Fin 2) (i : ℕ) := ![Z i, f i] j
  let limits : Fin 2 → c'.domain → ℝ := ![v, T]
  have smooth : ∀ᶠ i in atTop, ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fields j i) := by
    filter_upwards [hZ,hevol] with i h₁ h₂ j
    fin_cases j
    · exact h₁
    · exact h₂
  have lsm (j : Fin 2) : ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ (limits j) := by
    fin_cases j
    · exact hv
    · exact htest
  have jets (j : Fin 2) (x : c'.domain) :
      MapCInfConvergenceOnCompacts (extChartAt (𝓡 B.lim.dim) x).target
        (fun i => scalarOnE (I := 𝓡 B.lim.dim) x (fields j i ∘ c'.embed i))
        (scalarOnE (I := 𝓡 B.lim.dim) x (limits j)) := by
    fin_cases j
    · exact hjZ x
    · exact hjets x
  have pair := closedLine_actual_later_gradient_pairing (fun i => S.metric (c'.seq i) d)
    m' c'.embed c'.localDiffeo c'.metric fields limits smooth lsm jets
  let V (x : c'.domain) := m'.inner x (gradientFun m' v x) (gradientFun m' T x)
  have hV : Continuous V := (contMDiff_g_inner_of_smooth_sections m'
    ⟨_,gradientFun_smooth m' hv⟩ ⟨_,gradientFun_smooth m' htest⟩).continuous
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  let G i := S.metric (c.seq i) s
  let A i := (c.embed i).extend a₀ 0
  let D i z := (G i).inner z (gradientFun (G i) (Y i) z) (gradientFun (G i) (A i) z)
  let b (z : c.domain) := m.inner z (gradientFun m u z) (gradientFun m a₀ z)
  obtain ⟨data, lim⟩ := closedLine_directional_seed_chart_family G m c.embed c.localDiffeo
    c.injective c.metric Y u a₀ hY hu ha hcompact hj
  obtain ⟨hU, _, djet⟩ := heat (fun i => D i ∘ c.embed i) b (tsupport a₀) hcompact
    (data.mono fun _ e => e.1) (data.mono fun _ e => e.2.2) lim
  have left := closedLine_locally_uniform_of_slice_jets _ _ djet
  have actual : TendstoLocallyUniformly (fun i x => P (row i) (D i) d (c'.embed i x)) U atTop := by
    apply left.congr_inseparable
    filter_upwards [data] with i hi x
    apply Inseparable.of_eq
    change P (row i) ((c.embed i).extend (D i ∘ c.embed i) 0) d (c'.embed i x) = _
    rw [hi.2.1]
  have hleft : IsLeftAccumulationTime (R none).times d :=
    isLeftAccumulationTime_of_Ioo_subset (a := d-1) (by linarith)
      (fun q hq => (S.originalOpenPairs_times X.allTimes none).ge (hq.2.trans hd))
  intro x
  let cx : RegularSliceComparison (B.lim.metric d) x.val (fun i => S.metric i d)
      (S.sliceKernel d) (fun A => ν.real (B.lim.slice ⟨d,interior_subset hd₁⟩ '' A)) := {
    domain := c'.domain
    contains := x.property
    seq := c'.seq
    strict := c'.strict
    embed := c'.embed
    localDiffeo := c'.localDiffeo
    injective := c'.injective
    metric := c'.metric
    compactMass := c'.compactMass }
  have hm := ClosedNoncollapsedLimitPresentation.positive_chart_neighborhood (R none) B.lim
    ⟨d,interior_subset hd₁⟩ hleft x.val
  have metric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (S.metric (c'.seq i) s) (c.embed i) (c.localDiffeo i)) m m := by
    rw [hseq']
    exact c.metric
  apply closedStrongLine_two_chart_heat_limits_eq hh g hg p hlim y hsd.le hd L X hN hy
    (B.lim.metric d) x.val _ cx hm m c.embed c.localDiffeo c.injective metric a₀ ha hcompact
    U V hU.continuous.continuousAt hV.continuousAt _ pair
  let physical (n : ℕ) (a : N → ℝ) (z : N) :=
    (g n s).inner z (gradientFun (g n s) (y n 0 s) z) (gradientFun (g n s) a z)
  have seed (i : ℕ) : D i = physical (row i) (A i) := by
    change physical (X.seq (c.seq i)) (A i) = physical (X.seq (c'.seq i)) (A i)
    rw [hseq']
  change TendstoLocallyUniformly
    (fun i b => P (row i) (physical (row i) (A i)) d (c'.embed i b)) U atTop
  simpa only [← seed] using actual

end RicciFlow.VolumeDichotomy
