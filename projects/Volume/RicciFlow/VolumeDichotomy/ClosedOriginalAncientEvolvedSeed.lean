/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSignedLimit
import RicciFlow.VolumeDichotomy.ClosedHeatEvolutionWindowBounds

/-! # Smooth compactness of the actual evolution of bounded closed-row seeds -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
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

/-- The genuine closed heat evolutions of uniformly bounded smooth seeds have
a common smooth local limit on any specified later regular chart window.
The only bound on the seed is at its earlier source time. -/
theorem exists_smooth_evolved_seed_on_original_strict_past (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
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
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
    ∃ (τ : ℕ → ℕ) (v : ℝ × K.lim.Carrier → ℝ), StrictMono τ ∧
      ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ v D ∧
      TendstoLocallyUniformlyOn (fun n => F (τ n)) v atTop D ∧
      (∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × V),
        ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞ c.symm c.target →
          MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
            (fun n z => F (τ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      ∀ t ∈ Ioo l r, ∀ x : W, let g := (K.lim.metric t).restrictOpen W
        HasDerivAt (fun s => v (s, x.val)) (laplacian (LeviCivita g) g (fun y : W =>
          v (t, y.val)) x) t := by
  intro H f F D V
  let S := P.subsequence σ hσ.tendsto_atTop
  have hb := S.evolved_seed_caloric_and_square_mass hsl (hl.1.trans hl.2).le hrh ψ C hψ
  apply P.exists_original_strict_past_signed_heat_limit full hH σ hσ K W hl hr hlr hwide f
    (hb.mono fun _ h => h.1) (sq_nonneg C)
  filter_upwards [hb] with i hi t ht
  exact hi.2 t ⟨hl.1.le.trans ht.1, ht.2.trans hr.2.le⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
