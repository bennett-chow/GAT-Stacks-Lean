/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatJetsOnComparison
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowComparisonSliceJets

/-! # Physical heat-action limits at every later center of a prescribed chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

open Classical in
/-- The signed heat tests, extended through the earlier embeddings, converge
locally uniformly at the later physical slice embeddings. The limit is the
integral against the genuine transition density on the chosen two charts. -/
theorem original_window_slice_heat_on_prescribed_embeddings {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ s (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅) (w' : B.lim.Carrier) (d : ℝ) (hd : d ∈ interior B.lim.times),
          let η : (R none).times := ⟨d, B.lim.times_subset (interior_subset hd)⟩
          let ν := ((R none).conjugate.probability η : Measure ((R none).flow.Slice η))
          ∀ c' : RegularSliceComparison (B.lim.metric d) w' (fun i => P.metric i d)
              (P.sliceKernel d) (fun A => ν.real (B.lim.slice ⟨d,interior_subset hd⟩ '' A)),
            c'.seq = c.seq →
            (∀ i, ∃ hi : d ∈ (B.chart (θ i)).times, ∀ y : c'.domain,
              c'.embed i y = ((B.chart (θ i)).slice ⟨d,hi⟩ (B.toCarrier (θ i) y.val)).val) →
            ∀ {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          d ∈ Ioo l r →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (ψ : ℕ → c.domain → ℝ) (ψ₀ : c.domain → ℝ)
            (C : Set c.domain), IsCompact C →
          (∀ᶠ i in atTop, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (ψ i)) →
          (∀ᶠ i in atTop, ∀ y ∉ C, ψ i y = 0) → TendstoLocallyUniformly ψ ψ₀ atTop →
          let H i := heatKernelOverOfLocallySmooth (P.metric (c'.seq i)) ordConnected_Icc
            (P.ricciFlow (c'.seq i)).locallySmooth
          let U (x : c'.domain) := ∫ y in C, (R none).flow.regularPartHeatKernel
            (B.lim.toSpaceTime (x.val, ⟨d, interior_subset hd⟩))
            (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * ψ₀ y
              ∂regularChartOpenVolume K.lim s c.domain
          Continuous U ∧ TendstoLocallyUniformly (fun i x =>
            kernelEvolution (P.metric (c'.seq i)) (H i) s ((c.embed i).extend (ψ i) 0) d
              (c'.embed i x)) U atTop := by
  classical
  intro R θ hθ s hs w τ μ c hseq he B w' d hd η ν c' hseq' he'
    l₀ r₀ l r hl hr hlr hsl hrh hd' hwide ψ ψ₀ C hC hψ hsupp hlim H U
  let W := c'.domain
  let : Nonempty W := ⟨⟨w',c'.contains⟩⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) W.isOpen)
  let ev (n : ℕ) (f : N → ℝ) := kernelEvolution (P.metric n)
    (heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc (P.ricciFlow n).locallySmooth) s f
  let seed i := (c.embed i).extend (ψ i) 0
  let F i := pullFun (B.chart (θ i)) (B.toCarrier (θ i)) (fun z =>
    ev (c.seq i) (seed i) z.time z.point.val)
  let v (z : ℝ × B.lim.Carrier) := if ht : z.1 ∈ B.lim.times then
    ∫ y in C, (R none).flow.regularPartHeatKernel (B.lim.toSpaceTime (z.2, ⟨z.1,ht⟩))
      (K.lim.toSpaceTime (y.val, ⟨s,interior_subset hs⟩)) * ψ₀ y
        ∂regularChartOpenVolume K.lim s c.domain else 0
  let f (i : ℕ) (x : W) := ev (c'.seq i) (seed i) d (c'.embed i x)
  have full := P.original_window_full_heat_jets_on_prescribed_comparison hbh htimes σ hσ K
    θ hθ s hs w c hseq he B W hl hr hlr hsl hrh hwide ψ ψ₀ C hC hψ hsupp hlim
  have hval : TendstoLocallyUniformlyOn F v atTop (Ioo l r ×ˢ (W : Set B.lim.Carrier)) :=
    full.1
  have hmatch : ∀ᶠ i in atTop, ∀ x : W, f i x = F i (d,x.val) := by
    apply Eventually.of_forall
    intro i x
    obtain ⟨hi, hi'⟩ := he' i
    simp only [f, F, hseq', hi', SmoothConvergence.pullFun, dite_eq_left hi,
      RegularChart.toSpaceTime_time, RegularChart.toSpaceTime_point]
  have hsd := hsl.trans_lt (hl.1.trans hd'.1)
  obtain ⟨_, _, hseed⟩ := closedLine_varying_extended_seeds_bounded c.embed c.localDiffeo
    c.injective ψ ψ₀ hψ hC hsupp hlim
  have hc : ∀ᶠ i in atTop, Continuous (f i) := by
    filter_upwards [hseed] with i hreg
    have hsr : s ∈ (closedPoleSlab (P.depth (c'.seq i)) h hh).carrier := by
      obtain ⟨ht, _⟩ := he i
      rw [hseq', hseq]
      exact ((K.chart (θ i)).times_subset ht).2
    have hdr : d ∈ (closedPoleSlab (P.depth (c'.seq i)) h hh).carrier := by
      obtain ⟨ht, _⟩ := he' i
      rw [hseq', hseq]
      exact ((B.chart (θ i)).times_subset ht).2
    have hE := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (c'.seq i))
      ordConnected_Icc (P.ricciFlow (c'.seq i)).locallySmooth s hsr d hdr hsd.le
    have hsol := hE.solvesContinuousData s ⟨le_rfl,hsd⟩ (seed i) hreg.1.continuous
    exact hsol.continuous.comp_continuous
      (continuous_const.prodMk (c'.localDiffeo i).contMDiff.continuous)
      (fun x => ⟨⟨hsd.le,le_rfl⟩,mem_univ _⟩)
  have h := closedLine_comparison_slice_values W F v hd' f hmatch hc hval
  simpa only [v, dite_eq_left (interior_subset hd)] using h

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
