/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowEvolvedJetsOfValues
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowComparisonSliceJets
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Heat equation and physical slice derivatives of an identified compact heat integral -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 650000 in
-- The pullback chart and its physical embeddings have the same spacetime and slice derivatives.
/-- Pointwise identification of a bounded closed heat evolution determines the heat
equation of the limit and every spatial derivative on the prescribed later embeddings. -/
theorem original_window_evolved_heat_on_slice_embeddings {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    {l₀ r₀ l r : ℝ} (hl : l ∈ Ioo l₀ r₀) (hr : r ∈ Ioo l₀ r₀) (hlr : l < r)
    (hwide : Ioo l₀ r₀ ⊆ K.lim.times)
    {s : ℝ} (hsl : s ≤ l₀) (hrh : r₀ < h) (ψ : ℕ → N → ℝ) (C : ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i) ∧ ∀ x, |ψ i x| ≤ C) :
    let H (i : ℕ) := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    let f i := kernelEvolution (P.metric (σ i)) (H i) s (ψ i)
    let F i := pullFun (K.chart i) (K.toCarrier i) (fun z => f i z.time z.point.val)
    let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
    ∀ v : ℝ × K.lim.Carrier → ℝ, (∀ z ∈ D, Tendsto (fun i => F i z) atTop (𝓝 (v z))) →
      ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ v D ∧
      ∀ t ∈ Ioo l r, ∀ e : ℕ → W → N,
        (∀ᶠ i in atTop, ∃ ht : t ∈ (K.chart i).times, ∀ y : W,
          e i y = ((K.chart i).slice ⟨t,ht⟩ (K.toCarrier i y.val)).val) →
        let m := (K.lim.metric t).restrictOpen W
        let u (x : W) := v (t,x.val)
        (∀ x : W, HasDerivAt (fun s => v (s,x.val)) (laplacian (LeviCivita m) m u x) t) ∧
        ∀ x : W, MapCInfConvergenceOnCompacts (extChartAt (𝓡 K.lim.dim) x).target
          (fun i => scalarOnE (I := 𝓡 K.lim.dim) x (f i t ∘ e i))
          (scalarOnE (I := 𝓡 K.lim.dim) x u) := by
  intro H f F D v hval
  obtain ⟨τ, u, hτ, hs, hconv, _, heq⟩ :=
    P.exists_smooth_evolved_seed_on_original_window hbh htimes σ hσ K W hl hr hlr hwide
      hsl hrh ψ C hψ
  have he : EqOn v u D := fun z hz => tendsto_nhds_unique
    ((hval z hz).comp hτ.tendsto_atTop) (hconv.tendsto_at hz)
  have hv := hs.congr he
  refine ⟨hv, ?_⟩
  intro t ht e hemb m w
  have hslice : w = fun x : W => u (t,x.val) := funext fun x => he ⟨ht,x.property⟩
  refine ⟨?_, ?_⟩
  · intro x
    rw [hslice]
    apply (heq t ht x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
    exact he ⟨hq,x.property⟩
  · have jets := P.original_window_evolved_seed_jets_of_values hbh htimes σ hσ K W
      hl hr hlr hwide hsl hrh ψ C hψ v hval
    let S := P.subsequence σ hσ.tendsto_atTop
    have hcal := S.evolved_seed_caloric_and_square_mass hsl (hl.1.trans hl.2).le hrh ψ C hψ
    have smooth : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ (F i) D := by
      filter_upwards [P.original_window_caloric_on_chart htimes σ K,hcal] with i hi hc
      exact (hi.choose_spec l₀ r₀ (hl.1.trans hl.2).le hwide (f i) hc.1 l hl r hr
        hlr.le).jointSmooth.mono
        (prod_mono Subset.rfl (subset_univ _))
    apply closedLine_comparison_slice_jets W isOpen_Ioo F v ht (fun i => f i t ∘ e i)
      _ smooth hv jets
    filter_upwards [hemb] with i hi y
    obtain ⟨ht', hmap⟩ := hi
    change f i t (e i y) = _
    rw [hmap]
    simp only [F, SmoothConvergence.pullFun, dite_eq_left ht', RegularChart.toSpaceTime_time,
      RegularChart.toSpaceTime_point]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
