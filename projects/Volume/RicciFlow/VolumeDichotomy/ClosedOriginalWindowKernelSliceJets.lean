/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatJetsOnComparison
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowEvolvedHeatSlices

/-! # Spatial heat jets on the prescribed later slice embeddings -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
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
/-- The actual heat integral is smooth on the later chart. Every spatial
derivative of the closed heat evolutions converges there along the given
embeddings. Both slices retain the same prescribed comparison rows. -/
theorem original_window_heat_slice_jets_on_prescribed_embeddings {a b : ℝ} (hbh : b ≤ h)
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
          let f i := kernelEvolution (P.metric (c'.seq i)) (H i) s ((c.embed i).extend (ψ i) 0) d
          ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ U ∧
            (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i)) ∧
            ∀ x : c'.domain, MapCInfConvergenceOnCompacts (extChartAt (𝓡 B.lim.dim) x).target
              (fun i => scalarOnE (I := 𝓡 B.lim.dim) x (f i ∘ c'.embed i))
              (scalarOnE (I := 𝓡 B.lim.dim) x U) := by
  classical
  intro R θ hθ s hs w τ μ c hseq he B w' d hd η ν c' hseq' he'
    l₀ r₀ l r hl hr hlr hsl hrh hd' hwide ψ ψ₀ C hC hψ hsupp hlim H U f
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
  let σ' := σ ∘ θ
  have hσ' := hσ.comp hθ
  let A := (B.comp hθ).ofMapMap
  let W₁ : Opens A.lim.Carrier := W
  let : Nonempty W₁ := ‹Nonempty W›
  let : SigmaCompactSpace W₁ := ‹SigmaCompactSpace W›
  obtain ⟨b₀, _, hseed⟩ := closedLine_varying_extended_seeds_bounded c.embed c.localDiffeo
    c.injective ψ ψ₀ hψ hC hsupp hlim
  have full := P.original_window_full_heat_jets_on_prescribed_comparison hbh htimes σ hσ K
    θ hθ s hs w c hseq he B W hl hr hlr hsl hrh hwide ψ ψ₀ C hC hψ hsupp hlim
  have values (z : ℝ × A.lim.Carrier) (hz : z ∈ Ioo l r ×ˢ (W₁ : Set A.lim.Carrier)) :
      Tendsto (fun i => pullFun (A.chart i) (A.toCarrier i)
        (fun q => ev (σ' i) (seed i) q.time q.point.val) z) atTop (𝓝 (v z)) := by
    have hv : Tendsto (fun i => F i z) atTop (𝓝 (v z)) := full.1.tendsto_at hz
    change Tendsto (fun i => pullFun (A.chart i) (A.toCarrier i)
      (fun q => ev (c.seq i) (seed i) q.time q.point.val) z) atTop (𝓝 (v z)) at hv
    rw [hseq] at hv
    exact hv
  obtain ⟨hv,hj⟩ := P.original_window_evolved_heat_on_slice_embeddings hbh htimes σ' hσ' A W₁
    hl hr hlr hwide hsl hrh seed b₀ hseed v values
  have hU : ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ (fun x : W => v (d,x.val)) :=
    contMDiffOn_univ.mp (hv.comp (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn
      (fun x _ => ⟨hd',x.property⟩))
  have hsource := (P.subsequence σ' hσ'.tendsto_atTop).evolved_seed_caloric_and_square_mass
    hsl (hl.1.trans hl.2).le hrh seed b₀ hseed
  have hj' := (hj d hd' c'.embed (Eventually.of_forall he')).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [v, dite_eq_left (interior_subset hd)] using hU
  · filter_upwards [hsource] with i hi
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ev (c'.seq i) (seed i) d)
    rw [hseq',hseq]
    exact hi.1.sliceSmooth d ⟨hl.1.le.trans hd'.1.le, hd'.2.le.trans hr.2.le⟩
  · intro x
    change MapCInfConvergenceOnCompacts _ (fun i => scalarOnE (I := 𝓡 B.lim.dim) x
      (ev (c'.seq i) (seed i) d ∘ c'.embed i)) _
    rw [hseq', hseq]
    simpa only [v, dite_eq_left (interior_subset hd)] using! hj' x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
