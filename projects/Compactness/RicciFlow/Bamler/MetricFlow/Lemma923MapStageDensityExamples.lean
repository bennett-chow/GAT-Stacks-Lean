/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceDensityPositivity

/-!
# Examples for the stage identity and the density hypotheses of Lemma 9.23

Consumers of `Lemma923MapStageDensity` and `Lemma923MapStageDensityHyp` (Bamler, *Compactness
theory of the space of super Ricci flows*, Inventiones 2023, proof of Lemma 9.23, Claim 9.23.2).

- `exists_density_limit_pos_nhds_of_isChartRealization`: for a chart realization of chart data of
  nonzero dimension, the chart densities `chartFlowDensity` discharge every hypothesis of the
  density positivity headline `Realization.exists_density_limit_pos_nhds` (IC-72): `hS`, `hslab`,
  `hreg`, `hu`, `hPDE`, `hu0` and `hmass` (from `chartFlowDensity_spec`, the chart-image mass from
  the total mass), `hemb` (`IsChartRealization.measurableEmbedding_slice`) and `hν`
  (`IsChartRealization.comap_slice_eq_withDensity`). This is Claim 9.23.2 for chart realizations,
  with no hypothesis beyond the chart data.
- `exists_density_smooth_limit_chartFlowDensityOf`: for any family of conjugate heat flows whose
  intervals contain the chart windows, the flow-generic densities `chartFlowDensityOf` and the
  standalone `hS`, `hslab`, `hreg` (`ChartFlowLimit.isSolutionOn_toSolutionOn`,
  `ChartFlowLimit.Icc_window_subset_carrier`, `ChartFlowLimit.Ioo_window_subset_regular`)
  discharge the hypotheses of IC-45's density limit with the total-mass bound
  (`LocalFlowLimit.exists_density_smooth_limit_of_total_mass`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.StageDensityExamples

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r α : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **Claim 9.23.2 for chart realizations** (the CP-M assembly up to the mass step): for a chart
realization `D` of chart data of nonzero dimension with the bounds of Definition 9.20 and the
chart windows, IC-72's headline applies to the chart densities `chartFlowDensity`, so IC-45's
limit `v` of the pulled-back densities along some `φ` is positive on `[a, b] × closure O` for
some `a < 0 < b` and some open neighbourhood `O` of the centre. -/
theorem exists_density_limit_pos_nhds_of_isChartRealization [NeZero n]
    {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
      hr r₁ R₁}
    {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      (∀ K, K ⊆ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q) →
        IsCompact K → TendstoUniformlyOn (fun n => L.pullbackFun
          (chartFlowDensity ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hwk) (φ n)) v atTop K) ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∃ O : Set L.domain, IsOpen O ∧
        (⟨L.center, L.center_mem⟩ : L.domain) ∈ O ∧ ∀ σ ∈ Icc a b, ∀ q ∈ closure O,
          0 < v (σ, q.val) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  obtain ⟨hsol, hslab, hreg, hu, hPDE, hu0, hmass⟩ :=
    chartFlowDensity_spec hr ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hb hwk
  obtain ⟨φ, v, hφ, -, hvu, -, a, b, ha, hb', -, O, hO, hcO, -, hpos⟩ :=
    D.exists_density_limit_pos_nhds (fun k => hsol (L.sub k)) hslab hreg _ zero_le_one
      (fun k => hu (L.sub k)) (fun k => hPDE (L.sub k)) (fun k => hu0 (L.sub k))
      (fun k σ hσ => (setLIntegral_le_lintegral _ _).trans (hmass (L.sub k) σ hσ))
      h.measurableEmbedding_slice (h.comap_slice_eq_withDensity hwk)
  exact ⟨φ, v, hφ, hvu, a, b, ha, hb', O, hO, hcO, hpos⟩

/-- **IC-45's density limit for the flow-generic chart densities**: if the intervals `Jm (φ₀ i)`
of a family of conjugate heat flows contain the chart times of the convergence window, the
pull-backs of `chartFlowDensityOf` subconverge locally uniformly on the window
(`LocalFlowLimit.exists_density_smooth_limit_of_total_mass`, with `hS`, `hslab`, `hreg` from the
standalone lemmas and the density hypotheses from `chartFlowDensityOf_spec`). -/
theorem exists_density_smooth_limit_chartFlowDensityOf [NeZero n] {tk : ℕ → ℝ}
    (L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (tk k)).castDim (hn k)) hr r₁ R₁)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (tk k)).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes) {Jm : ℕ → Set ℝ}
    (hJ : ∀ m, Jm m ⊆ (P (some m)).times) (hJc : ∀ m, (Jm m).OrdConnected)
    (μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow)
    (hJi : ∀ i, Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2 + tk i) (r ^ 2 / 3 + tk i) ⊆ Jm (φ₀ i)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun (chartFlowDensityOf ψ hn yk tk r hJ hJc μ)
        (φ n)) v atTop (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)) := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  have key := fun k =>
    chartFlowDensityOf_spec hr ψ hn yk tk hwk hJ hJc μ le_rfl le_rfl (L.sub k) (hJi (L.sub k))
  obtain ⟨φ, v, hφ, -, hvl, -⟩ := L.exists_density_smooth_limit_of_total_mass
    (ChartFlowLimit.isSolutionOn_toSolutionOn hb L) (ChartFlowLimit.Icc_window_subset_carrier r)
    (ChartFlowLimit.Ioo_window_subset_regular r) (chartFlowDensityOf ψ hn yk tk r hJ hJc μ)
    zero_le_one (fun k => (key k).1) (fun k => (key k).2.1) (fun k => (key k).2.2.1)
    (fun k => (key k).2.2.2)
  exact ⟨φ, v, hφ, hvl⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.StageDensityExamples
