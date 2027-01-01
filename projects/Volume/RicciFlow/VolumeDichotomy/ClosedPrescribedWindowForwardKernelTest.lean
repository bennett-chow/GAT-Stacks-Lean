/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatJetsOnComparison

/-! # The actual compact kernel integral solves the forward heat equation on every later chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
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
/-- The integral of the actual transition kernel against a compact signed initial test is
smooth on the later chart and has time derivative given by its physical slice Laplacian. -/
theorem original_window_forward_equation_for_compact_kernel_tests {a b : ℝ} (hbh : b ≤ h)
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
            (Option.map σ)) ∅) (W' : Opens B.lim.Carrier) [Nonempty W'] [SigmaCompactSpace W']
          {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (ψ : ℕ → c.domain → ℝ) (ψ₀ : c.domain → ℝ)
            (C : Set c.domain), IsCompact C →
          (∀ᶠ i in atTop, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (ψ i)) →
          (∀ᶠ i in atTop, ∀ y ∉ C, ψ i y = 0) → TendstoLocallyUniformly ψ ψ₀ atTop →
          let D := Ioo l r ×ˢ (W' : Set B.lim.Carrier)
          let v (z : ℝ × B.lim.Carrier) := if ht : z.1 ∈ B.lim.times then
            ∫ y in C, (R none).flow.regularPartHeatKernel
              (B.lim.toSpaceTime (z.2, ⟨z.1, ht⟩))
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * ψ₀ y
                ∂regularChartOpenVolume K.lim s c.domain
            else 0
          ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ v D ∧
            ∀ d ∈ Ioo l r, ∀ x : W', let g := (B.lim.metric d).restrictOpen W'
              HasDerivAt (fun t => v (t,x.val))
                (laplacian (LeviCivita g) g (fun y : W' => v (d,y.val)) x) d := by
  classical
  intro R θ hθ s hs w τ μ c hseq he B W' hne hsig l₀ r₀ l r hl hr hlr hsl hrh hwide
    ψ ψ₀ C hC hψ hsupp hlim D v
  have full := P.original_window_full_heat_jets_on_prescribed_comparison hbh htimes σ hσ K
    θ hθ s hs w c hseq he B W' hl hr hlr hsl hrh hwide ψ ψ₀ C hC hψ hsupp hlim
  let A := (B.comp hθ).ofMapMap
  let W : Opens A.lim.Carrier := W'
  let : Nonempty W := hne
  let : SigmaCompactSpace W := hsig
  let seed (i : ℕ) := (c.embed i).extend (ψ i) 0
  obtain ⟨b₀, _, hb₀⟩ := closedLine_varying_extended_seeds_bounded c.embed c.localDiffeo
    c.injective ψ ψ₀ hψ hC hsupp hlim
  obtain ⟨α,u,hα,hu,hlimu,_,heat⟩ := P.exists_smooth_evolved_seed_on_original_window hbh htimes
    (σ ∘ θ) (hσ.comp hθ) A W hl hr hlr hwide hsl hrh seed b₀ hb₀
  have same : EqOn v u D := by
    intro z hz
    have hv := full.1.tendsto_at hz
    rw [hseq] at hv
    exact tendsto_nhds_unique (hv.comp hα.tendsto_atTop) (hlimu.tendsto_at hz)
  refine ⟨hu.congr same, ?_⟩
  intro d hd x g
  have slice : (fun y : W' => v (d,y.val)) = fun y : W' => u (d,y.val) :=
    funext fun y => same ⟨hd,y.property⟩
  rw [slice]
  apply (heat d hd x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hd] with t ht
  exact same ⟨ht,x.property⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
