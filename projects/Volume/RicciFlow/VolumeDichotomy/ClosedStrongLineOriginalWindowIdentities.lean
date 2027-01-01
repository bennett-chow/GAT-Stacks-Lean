/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineOriginalSignedLimit
import RicciFlow.VolumeDichotomy.ClosedStrongLinePhysicalBands
import RicciFlow.VolumeDichotomy.ClosedStrongLineStageCoordinate

import RicciFlow.VolumeDichotomy.ClosedStrongLineCommonEnergies
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowRigidEnergyLimit

/-! # A stationary unit-gradient coordinate on each original interior chart

Choose the splitting functions on the entire sequence before choosing a chart,
a physical interval, or either extraction. Their two original closed-flow
energies control the two spatial derivatives of the same smooth signed limit.
-/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator Function
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

attribute [local instance] borelOf

set_option maxHeartbeats 850000 in
-- The two defect energies are identified on the same dependent comparison chart.
/-- The same choice of closed splitting functions gives, on each interior
regular chart, a smooth subsequential limit with unit gradient, zero
covariant Hessian and zero time derivative at every point. -/
theorem closedStrongLine_exists_rigid_signed_limit_on_original_windows
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
      (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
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
            let u (p : W) := v (t, p.val)
            normGradSqFun m u x = 1 ∧ hessTensorAt m u x = 0 ∧
              HasDerivAt (fun q => v (q, x.val)) 0 t := by
  intro H hsplit
  obtain ⟨y, hy, henergy⟩ :=
    closedStrongLine_exists_common_coordinates_vanishing_energies hh g hg p hδ hlim hsplit
  refine ⟨y, hy, ?_⟩
  intro hN X s hs P a b hbh htimes σ hσ K W _ _ l₀ r₀ l r hl hr hlr hrh hwide F D V
  obtain ⟨τ, v, hτ, hv, hval, hjets, hheat⟩ := closedStrongLine_original_window_signed_heat_limit
    hh g hg p hlim y hy hN X s hs hbh htimes σ hσ K W hl hr hlr hrh hwide
  refine ⟨τ, v, hτ, hv, hval, hjets, ?_⟩
  let idx := X.seq ∘ s ∘ σ
  have hi : StrictMono idx := X.seq_strict.comp (hs.comp hσ)
  let f (i : ℕ) := y (idx i) 0
  have hwhole := closedStrongLine_eventually_contains_physical_band (hl.1.trans hl.2).le hrh hlim
  have hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l₀ r₀ (hl.1.trans hl.2).le)
      (leviCivitaFamily (P.metric (σ i))) (f i) := by
    filter_upwards [hi.tendsto_atTop.eventually hy, hi.tendsto_atTop.eventually hwhole]
      with i hsplit hband
    exact strongSplitting_component_classical_on_subband (g (idx i)) (p (idx i)) hsplit 0
      (hl.1.trans hl.2).le hband
  let κ := idx ∘ τ
  have hk : Tendsto κ atTop atTop := (hi.comp hτ).tendsto_atTop
  obtain ⟨ε, hε, he⟩ := closedStrongLine_exists_band hlr.le (hr.2.trans hrh)
  have hrε := (splitting_time_order (T := h) hε.1 hε.2 zero_lt_one).2
  have within := Ioo_subset_Icc_self.trans he
  have hc := hk.eventually (closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε hy)
  have hzG := (henergy ε hε).1.comp hk
  simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul, ite_true] at hzG
  apply P.original_window_signed_rigidity_of_closed_energies hbh htimes σ hσ K W
    hl hr hlr hwide f hf τ hτ v hv hjets hheat hrε within
  · exact hc
  · exact hzG
  · exact (henergy ε hε).2.comp hk

end RicciFlow.VolumeDichotomy
