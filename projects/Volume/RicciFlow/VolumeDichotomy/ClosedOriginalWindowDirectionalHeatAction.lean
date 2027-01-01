/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSliceHeatAction
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalSeedChartFamily

/-! # Heat evolution of the physical signed derivative on the chosen chart embeddings -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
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
/-- The heat evolutions of the actual earlier directional derivatives converge
on the chosen later embeddings to the integral of the limiting directional
derivative. Both chart families and all transition measures use the same rows. -/
theorem original_window_directional_heat_on_prescribed_slices {a b : ℝ} (hbh : b ≤ h)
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
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (a₀ u : c.domain → ℝ) (Y : ℕ → N → ℝ),
          ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ a₀ → HasCompactSupport a₀ →
          ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ u →
          (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y i)) →
          (∀ x : c.domain, MapCInfConvergenceOnCompacts (extChartAt (𝓡 K.lim.dim) x).target
            (fun i => scalarOnE (I := 𝓡 K.lim.dim) x (Y i ∘ c.embed i))
            (scalarOnE (I := 𝓡 K.lim.dim) x u)) →
          let g := (K.lim.metric s).restrictOpen c.domain
          let G (i : ℕ) := P.metric (c.seq i) s
          let D i (z : N) := (G i).inner z (gradientFun (G i) (Y i) z)
            (gradientFun (G i) ((c.embed i).extend a₀ 0) z)
          let v (y : c.domain) := g.inner y (gradientFun g u y) (gradientFun g a₀ y)
          let H i := heatKernelOverOfLocallySmooth (P.metric (c'.seq i)) ordConnected_Icc
            (P.ricciFlow (c'.seq i)).locallySmooth
          let U (x : c'.domain) := ∫ y in tsupport a₀, (R none).flow.regularPartHeatKernel
            (B.lim.toSpaceTime (x.val, ⟨d,interior_subset hd⟩))
            (K.lim.toSpaceTime (y.val, ⟨s,interior_subset hs⟩)) * v y
              ∂regularChartOpenVolume K.lim s c.domain
          Continuous U ∧ TendstoLocallyUniformly (fun i x =>
            kernelEvolution (P.metric (c'.seq i)) (H i) s (D i) d (c'.embed i x)) U atTop := by
  classical
  intro R θ hθ s hs w τ μ c hseq he B w' d hd η ν c' hseq' he'
    l₀ r₀ l r hl hr hlr hsl hrh hd' hwide a₀ u Y ha hC hu hY hj g G D v H U
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  have family := closedLine_directional_seed_chart_family G g c.embed c.localDiffeo
    c.injective c.metric Y u a₀ hY hu ha hC hj
  have data : ∀ᶠ i in atTop,
      ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (D i ∘ c.embed i) ∧
      (c.embed i).extend (D i ∘ c.embed i) 0 = D i ∧ ∀ y ∉ tsupport a₀, D i (c.embed i y) = 0 :=
    family.1
  have heat := P.original_window_slice_heat_on_prescribed_embeddings hbh htimes σ hσ K
    θ hθ s hs w c hseq he B w' d hd c' hseq' he' hl hr hlr hsl hrh hd' hwide
    (fun i => D i ∘ c.embed i) v (tsupport a₀) hC (data.mono fun _ hi => hi.1)
    (data.mono fun _ hi => hi.2.2) family.2
  refine ⟨heat.1, ?_⟩
  intro V hV x
  obtain ⟨A,hA,hx⟩ := heat.2 V hV x
  refine ⟨A,hA, ?_⟩
  filter_upwards [data,hx] with i hi hx y hy
  simpa only [hi.2.1] using hx y hy

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
