/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSignedLimit
import RicciFlow.VolumeDichotomy.ClosedStrongLinePhysicalBands
import RicciFlow.VolumeDichotomy.ClosedStrongLineStageCoordinate

/-! # Caloric compactness for the signed splitting coordinate on the original window

For a coordinate fixed on the original closed flows, its source row on the chart is
`X.seq (s (σ i))`. The weak defects, square mass, metric and heat density can all
be tested on this row before passing to the same further subsequence.
-/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Smooth signed caloric compactness for the actual splitting field on each
interior member of the original closed-source atlas. The choice of the field
precedes both atlas subsequences and every compact time or space restriction. -/
theorem closedStrongLine_original_window_signed_heat_limit
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    ∀ (s : ℕ → ℕ) (hs : StrictMono s),
    let P := (X.closedNoncollapsedPresentation hh g hg p L hN).subsequence s hs.tendsto_atTop
    ∀ {a b : ℝ}, b ≤ h →
      (∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b) →
      ∀ (σ : ℕ → ℕ), StrictMono σ →
      ∀ K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
        ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
          (Option.map σ)) ∅,
      ∀ (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
        {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → r₀ < h →
        Ioo l₀ r₀ ⊆ K.lim.times →
        let F i := pullFun (K.chart i) (K.toCarrier i)
          (fun z => y (X.seq (s (σ i))) 0 z.time z.point.val)
        let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
        let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
        ∃ (τ : ℕ → ℕ) (v : ℝ × K.lim.Carrier → ℝ), StrictMono τ ∧
          ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ v D ∧
          TendstoLocallyUniformlyOn (fun n => F (τ n)) v atTop D ∧
          (∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × V),
            ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞ c.symm c.target →
              MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
                (fun n z => F (τ n) (c.symm z)) (fun z => v (c.symm z))) ∧
          ∀ t ∈ Ioo l r, ∀ x : W, let m := (K.lim.metric t).restrictOpen W
            HasDerivAt (fun q => v (q, x.val))
              (laplacian (LeviCivita m) m (fun z : W => v (t, z.val)) x) t := by
  intro H hy hN X s hs P a b hbh htimes σ hσ K W _ _ l₀ r₀ l r hl hr hlr hrh hwide F D V
  let idx := X.seq ∘ s ∘ σ
  have ht : Tendsto idx atTop atTop := (X.seq_strict.comp (hs.comp hσ)).tendsto_atTop
  have hbin := closedStrongLine_eventually_contains_physical_band (hl.1.trans hl.2).le hrh hlim
  have hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l₀ r₀ (hl.1.trans hl.2).le)
      (leviCivitaFamily (P.metric (σ i))) (y (idx i) 0) := by
    filter_upwards [ht.eventually hy, ht.eventually hbin] with i hi hband
    exact strongSplitting_component_classical_on_subband (g (idx i)) (p (idx i)) hi 0
      (hl.1.trans hl.2).le hband
  obtain ⟨B, hB, hm⟩ := closedStrongLine_square_mass_on_physical_band hh g hg p hlim y hy
    l r hlr.le (hr.2.trans hrh)
  exact P.exists_original_window_signed_heat_limit hbh htimes σ hσ K W hl hr hlr hwide
    (fun i => y (idx i) 0) hf hB (ht.eventually hm)

end RicciFlow.VolumeDichotomy
