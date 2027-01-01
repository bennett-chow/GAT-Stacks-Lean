/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensity
import RicciFlow.Geometry.RicciFlowConjugateHeat
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume

/-!
# The density-limit hypotheses for the chart densities of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), Claims 9.23.2
and 9.23.4(a): the pulled-back conjugate heat densities `v^i` subconverge because each is a
smooth nonnegative solution of the conjugate heat equation `□* v = 0` of total mass at most `1`.

This file (checkpoint CP-M-b, part b2) proves these hypotheses of the density limit
(`LocalFlowLimit.exists_density_smooth_limit`, IC-45, and its slab form
`exists_density_smooth_limit_of_subset`, IC-77) for the chart densities `chartFlowDensity` and
`chartFlowDensityOf` of `Lemma923MapStageDensity`: on the base balls of the local flow limit of
chart flows, at the stages `σ` of a slab, they are smooth, solve
`-∂_σ u = Δ_{g(σ)} u - R_{g(σ)} u`, are nonnegative, and have total mass at most `1`.

The chart density of a conjugate heat flow (FB-8, Definition 9.11 (5)) solves the conjugate heat
equation `-∂_t v = Δ v + ½ tr(∂_t g') v` of the chart's Ricci flow, which is `□* v = 0`
(`IsRicciFlowOn.isConjugateHeatOn_iff`). The base ball is an open subset of the chart, on which the
Laplacian and the scalar curvature of the restricted metric are those of the chart
(`laplacian_restrictOpen`, `metricScalarAt_restrictOpen`), and the restricted volume is the
restriction of the volume (`setLIntegral_restrictOpen`); the stage `σ` is the chart time `σ + t`.

## Main results

- `ChartFlow.contMDiffOn_ballFun`, `ChartFlow.hasDerivAt_ballFun`, `ChartFlow.lintegral_ballFun_le`:
  smoothness, the conjugate heat equation and the mass of a function on a chart pass to its
  reading on the base ball.
- `RegularChart.ballFun_chartConjugateDensity_spec`: IC-45's hypotheses `hu`, `hPDE`, `hu0` and
  the total-mass form of `hmass` for the density of a conjugate heat flow in one regular chart,
  read on the base ball, on every slab whose chart times lie in the chart interval and in the
  interval of the flow.
- `Lemma923Map.chartFlowDensityOf_spec` (flow-generic, per index, on a slab) and
  `Lemma923Map.chartFlowDensity_spec` (the pairs' own conjugate flows, every index, on the whole
  window, with `hS`, `hslab`, `hreg`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf IsConjugateHeatOn)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

/-! ### Reading a function on a chart on the base ball -/

namespace Bamler.MetricFlow.SmoothConvergence.ChartFlow

variable {d n : ℕ}

/-- **Smoothness passes to the base ball**: if `(t, y) ↦ v(t, y)` is smooth on
`(a + t₀, b + t₀) × M'`, then `ballFun` is smooth on `(a, b) × B`. -/
theorem contMDiffOn_ballFun (c : ChartFlow.{u} d) (h : d = n) (r : ℝ) {v : ℝ → c.Carrier → ℝ}
    {a b : ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × c.Carrier => v q.1 q.2)
      (Ioo (a + c.time) (b + c.time) ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (c.ballFun h r v)) (Ioo a b ×ˢ univ) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r =>
        q.1 + c.time) :=
    (contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓡 d) ∞
      (fun q : ℝ × baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r =>
        c.uncast h q.2.val) :=
    (isLocalDiffeomorph_uncast h c).contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
  exact hv.comp (h1.prodMk h2).contMDiffOn
    fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩

/-- **The conjugate heat equation passes to the base ball**: if `v` solves
`-∂_t v = Δ_{g(t)} v - R_{g(t)} v` at `(σ + t₀, x)` with a smooth slice, then `ballFun` solves
`-∂_σ u = Δ_{g_B(σ)} u - R_{g_B(σ)} u` at `(σ, x)` for the metric `g_B(σ)` of the restricted
shifted flow `ballSolution` (the base ball is open in the chart). -/
theorem hasDerivAt_ballFun (c : ChartFlow.{u} d) (h : d = n) {r : ℝ} (hr : 0 < r)
    {v : ℝ → c.Carrier → ℝ} {σ : ℝ}
    (x : baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r)
    (hsl : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (v (σ + c.time)))
    (hd : HasDerivAt (fun s => v s (c.uncast h x.val))
      (-(laplacian (LeviCivita (c.metric (σ + c.time))) (c.metric (σ + c.time)) (v (σ + c.time))
          (c.uncast h x.val) -
        metricScalarAt (c.metric (σ + c.time)) (c.uncast h x.val) *
          v (σ + c.time) (c.uncast h x.val))) (σ + c.time)) :
    HasDerivAt (fun σ' => c.ballFun h r v σ' x)
      (-(laplacian (LeviCivita ((ballSolution (c.castDim h).metric (c.castDim h).time
            (c.castDim h).point r (r ^ 2) (pow_pos hr 2)).base.metric σ))
          ((ballSolution (c.castDim h).metric (c.castDim h).time (c.castDim h).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) (c.ballFun h r v σ) x -
        metricScalarAt ((ballSolution (c.castDim h).metric (c.castDim h).time (c.castDim h).point r
            (r ^ 2) (pow_pos hr 2)).base.metric σ) x * c.ballFun h r v σ x)) σ := by
  subst h
  rw [ballSolution_metric]
  have e1 := laplacian_restrictOpen (c.metric (σ + c.time))
    (baseBall c.metric c.time c.point r) (v (σ + c.time)) hsl x
  have e2 := metricScalarAt_restrictOpen (c.metric (σ + c.time))
    (baseBall c.metric c.time c.point r) x
  exact (hd.comp_add_const σ c.time).congr_deriv
    (congrArg Neg.neg (congrArg₂ HSub.hSub e1.symm (congrArg₂ HMul.hMul e2.symm rfl)))

/-- **The mass on the base ball is at most the mass on the chart**: the volume of the restricted
metric is the restriction of the volume to the base ball (`setLIntegral_restrictOpen`). -/
theorem lintegral_ballFun_le (c : ChartFlow.{u} d) (h : d = n) {r : ℝ} (hr : 0 < r)
    (v : ℝ → c.Carrier → ℝ) (σ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (c.ballFun h r v σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r)
          ((ballSolution (c.castDim h).metric (c.castDim h).time (c.castDim h).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) ≤
      ∫⁻ y, ENNReal.ofReal (v (σ + c.time) y)
        ∂riemannianVolumeMeasure (𝓡 d) c.Carrier (c.metric (σ + c.time)) := by
  subst h
  rw [ballSolution_metric]
  have hU : MeasurableSet[borel c.Carrier] (baseBall c.metric c.time c.point r : Set c.Carrier) :=
    MeasurableSpace.measurableSet_generateFrom (baseBall c.metric c.time c.point r).isOpen
  have key := DifferentialGeometry.Geometry.Measure.setLIntegral_restrictOpen
    (c.metric (σ + c.time)) (baseBall c.metric c.time c.point r) hU subset_rfl
    (fun y => ENNReal.ofReal (v (σ + c.time) y))
  dsimp only at key
  rw [Subtype.coe_preimage_self, Measure.restrict_univ] at key
  exact key.le.trans (setLIntegral_le_lintegral _ _)

end Bamler.MetricFlow.SmoothConvergence.ChartFlow

/-! ### The chart density of a conjugate heat flow -/

namespace Bamler.MetricFlow.RegularChart

variable {I : Set ℝ} {F : MetricFlow.{u} I}

section Density

attribute [local instance] borelOf

variable (φ : F.RegularChart) {J : Set ℝ} (hJI : J ⊆ I) (hJc : J.OrdConnected)
  (μ : (F.restrict hJI).ConjugateHeatFlow)

/-- **The chart density has total mass at most `1`** at the times of `J ∩ I'` with a later time
of `J ∩ I'`: `∫ v dg'_t = μ_t(φ_t(M')) ≤ 1`. -/
theorem lintegral_chartConjugateDensity_le_one {t : ℝ} (ht : t ∈ J) (ht' : t ∈ φ.times)
    (hr : ∃ r, r ∈ J ∧ r ∈ φ.times ∧ t < r) :
    ∫⁻ y, ENNReal.ofReal (φ.chartConjugateDensity hJI hJc μ t y)
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) ≤ 1 := by
  have h := φ.measure_image_slice_of_sigmaCompact ht'
    (φ.comap_eq_withDensity_chartConjugateDensity hJI hJc μ ht ht' hr) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [← h]
  exact prob_le_one

/-- On an open interval `(α, β)` of times in `J` and in the chart interval, the chart density
solves the conjugate heat equation on a closed interval around every time of `(α, β)`. -/
theorem exists_isConjugateHeatOn_chartConjugateDensity {α β t : ℝ} (hJ : Ioo α β ⊆ J)
    (hφ : Ioo α β ⊆ φ.times) (ht : t ∈ Ioo α β) :
    ∃ c d : ℝ, c < t ∧ t < d ∧ Ioo c d ⊆ φ.times ∧
      IsConjugateHeatOn φ.metric c d (φ.chartConjugateDensity hJI hJc μ) := by
  obtain ⟨h1, h2⟩ := ht
  have hc : (α + t) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have hd : (t + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have he : ((t + β) / 2 + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  refine ⟨(α + t) / 2, (t + β) / 2, by linarith, by linarith,
    fun s hs => hφ ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  exact φ.isConjugateHeatOn_chartConjugateDensity hJI hJc μ (hJ hc) (hφ hc) (hJ hd) (hφ hd)
    ⟨_, hJ he, hφ he, by linarith⟩ (by linarith)

/-- **IC-45's hypotheses for the density of a conjugate heat flow in one regular chart**, read on
the base ball `B` of radius `r` of the chart flow at `(y, t₀)` transported along `h`: if the
chart times `(a + t₀, b + t₀)` lie in `J` and in the chart interval, then on the slab `(a, b)` the
function `u = ballFun` is smooth on `(a, b) × B`, solves `-∂_σ u = Δ u - R u` for the metrics of
`ballSolution`, is nonnegative, and has total mass at most `1`. -/
theorem ballFun_chartConjugateDensity_spec {n : ℕ} (h : φ.dim = n) (y : φ.Carrier) (t₀ : ℝ)
    {r : ℝ} (hr : 0 < r) {a b : ℝ} (hJ : Ioo (a + t₀) (b + t₀) ⊆ J)
    (hφ : Ioo (a + t₀) (b + t₀) ⊆ φ.times) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry ((φ.toChartFlow y t₀).ballFun h r (φ.chartConjugateDensity hJI hJc μ)))
      (Ioo a b ×ˢ univ) ∧
    (∀ σ ∈ Ioo a b, ∀ x, HasDerivAt
      (fun σ' => (φ.toChartFlow y t₀).ballFun h r (φ.chartConjugateDensity hJI hJc μ) σ' x)
      (-(laplacian (LeviCivita ((ballSolution ((φ.toChartFlow y t₀).castDim h).metric
            ((φ.toChartFlow y t₀).castDim h).time ((φ.toChartFlow y t₀).castDim h).point r
            (r ^ 2) (pow_pos hr 2)).base.metric σ))
          ((ballSolution ((φ.toChartFlow y t₀).castDim h).metric
            ((φ.toChartFlow y t₀).castDim h).time ((φ.toChartFlow y t₀).castDim h).point r
            (r ^ 2) (pow_pos hr 2)).base.metric σ)
          ((φ.toChartFlow y t₀).ballFun h r (φ.chartConjugateDensity hJI hJc μ) σ) x -
        metricScalarAt ((ballSolution ((φ.toChartFlow y t₀).castDim h).metric
            ((φ.toChartFlow y t₀).castDim h).time ((φ.toChartFlow y t₀).castDim h).point r
            (r ^ 2) (pow_pos hr 2)).base.metric σ) x *
          (φ.toChartFlow y t₀).ballFun h r (φ.chartConjugateDensity hJI hJc μ) σ x)) σ) ∧
    (∀ σ ∈ Ioo a b, ∀ x,
      0 ≤ (φ.toChartFlow y t₀).ballFun h r (φ.chartConjugateDensity hJI hJc μ) σ x) ∧
    (∀ σ ∈ Ioo a b,
      ∫⁻ x, ENNReal.ofReal
          ((φ.toChartFlow y t₀).ballFun h r (φ.chartConjugateDensity hJI hJc μ) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (baseBall ((φ.toChartFlow y t₀).castDim h).metric ((φ.toChartFlow y t₀).castDim h).time
            ((φ.toChartFlow y t₀).castDim h).point r)
          ((ballSolution ((φ.toChartFlow y t₀).castDim h).metric
            ((φ.toChartFlow y t₀).castDim h).time ((φ.toChartFlow y t₀).castDim h).point r
            (r ^ 2) (pow_pos hr 2)).base.metric σ) ≤ ENNReal.ofReal 1) := by
  have hst : ∀ σ ∈ Ioo a b, σ + t₀ ∈ Ioo (a + t₀) (b + t₀) :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hlater : ∀ σ ∈ Ioo a b, ∃ r', r' ∈ J ∧ r' ∈ φ.times ∧ σ + t₀ < r' := fun σ hσ =>
    have hl : (σ + t₀ + (b + t₀)) / 2 ∈ Ioo (a + t₀) (b + t₀) :=
      ⟨by linarith [hσ.1, hσ.2], by linarith [hσ.2]⟩
    ⟨_, hJ hl, hφ hl, by linarith [hσ.2]⟩
  refine ⟨?_, fun σ hσ x => ?_, fun σ hσ x => ?_, fun σ hσ => ?_⟩
  · refine (φ.toChartFlow y t₀).contMDiffOn_ballFun h r fun q hq => ?_
    obtain ⟨c, d, hc, hd, -, hcon⟩ :=
      φ.exists_isConjugateHeatOn_chartConjugateDensity hJI hJc μ hJ hφ hq.1
    exact (hcon.jointSmooth.contMDiffAt
      (prod_mem_nhds (Ioo_mem_nhds hc hd) univ_mem)).contMDiffWithinAt
  · obtain ⟨c, d, hc, hd, hcd, hcon⟩ :=
      φ.exists_isConjugateHeatOn_chartConjugateDensity hJI hJc μ hJ hφ (hst σ hσ)
    exact (φ.toChartFlow y t₀).hasDerivAt_ballFun h hr x (hcon.sliceSmooth _ ⟨hc.le, hd.le⟩)
      (((φ.isRicciFlowOn.isConjugateHeatOn_iff hcd).1 hcon).2.2.2 _ ⟨hc, hd⟩ _)
  · exact φ.chartConjugateDensity_nonneg hJI hJc μ (hJ (hst σ hσ)) (hφ (hst σ hσ))
      (hlater σ hσ) _
  · refine ((φ.toChartFlow y t₀).lintegral_ballFun_le h hr _ σ).trans ?_
    rw [ENNReal.ofReal_one]
    exact φ.lintegral_chartConjugateDensity_le_one hJI hJc μ (hJ (hst σ hσ)) (hφ (hst σ hσ))
      (hlater σ hσ)

end Density

end Bamler.MetricFlow.RegularChart

/-! ### The chart densities of a local flow limit of chart flows -/

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- Slabs of the convergence window of a local flow limit of chart flows, shifted by the base
time `t`, lie in the chart window `(t - r², t + r²)`. -/
theorem Ioo_add_subset_window {r a b : ℝ} (hsa : (-(r ^ 2) + r ^ 2 / 3) / 2 ≤ a)
    (hsb : b ≤ r ^ 2 / 3) (t : ℝ) : Ioo (a + t) (b + t) ⊆ Ioo (t - r ^ 2) (t + r ^ 2) :=
  fun _ hσ => ⟨by nlinarith [hσ.1, sq_nonneg r], by nlinarith [hσ.2, sq_nonneg r]⟩

section Density

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **IC-45's hypotheses for the chart densities of a family of conjugate heat flows**
(flow-generic, per index, on a slab): for a slab `(a, b)` of the convergence window
`((-r² + r²/3)/2, r²/3)` whose chart times `(a + t_i, b + t_i)` lie in `Jm (φ₀ i)`, the density
`chartFlowDensityOf … i` is smooth on `(a, b) × B_i`, solves `-∂_σ u = Δ u - R u` for the metrics
of the base-ball flow, is nonnegative, and has total mass at most `1` on the base ball `B_i`. These
are the hypotheses `hu`, `hPDE`, `hu0` of `exists_density_smooth_limit_of_subset` and of its
total-mass form at the index `i = L.sub k`. -/
theorem chartFlowDensityOf_spec {n : ℕ} {r : ℝ} (hr : 0 < r) {φ₀ : ℕ → ℕ}
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes) {Jm : ℕ → Set ℝ}
    (hJ : ∀ m, Jm m ⊆ (P (some m)).times) (hJc : ∀ m, (Jm m).OrdConnected)
    (μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow) {a b : ℝ}
    (hsa : (-(r ^ 2) + r ^ 2 / 3) / 2 ≤ a) (hsb : b ≤ r ^ 2 / 3) (i : ℕ)
    (hJi : Ioo (a + tk i) (b + tk i) ⊆ Jm (φ₀ i)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (chartFlowDensityOf ψ hn yk tk r hJ hJc μ i)) (Ioo a b ×ˢ univ) ∧
    (∀ σ ∈ Ioo a b, ∀ x,
      HasDerivAt (fun σ' => chartFlowDensityOf ψ hn yk tk r hJ hJc μ i σ' x)
        (-(laplacian (LeviCivita ((ballSolution
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ))
          ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) (chartFlowDensityOf ψ hn yk tk r hJ hJc μ i σ) x -
          metricScalarAt ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) x *
            chartFlowDensityOf ψ hn yk tk r hJ hJc μ i σ x)) σ) ∧
    (∀ σ ∈ Ioo a b, ∀ x, 0 ≤ chartFlowDensityOf ψ hn yk tk r hJ hJc μ i σ x) ∧
    (∀ σ ∈ Ioo a b,
      ∫⁻ x, ENNReal.ofReal (chartFlowDensityOf ψ hn yk tk r hJ hJc μ i σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r)
          ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) ≤ ENNReal.ofReal 1) :=
  (ψ i).ballFun_chartConjugateDensity_spec (hJ (φ₀ i)) (hJc (φ₀ i)) (μ (φ₀ i)) (hn i) (yk i)
    (tk i) hr hJi fun _ hσ =>
      (hwk i (Ioo_subset_Icc_self (Ioo_add_subset_window hsa hsb (tk i) hσ))).1

/-- **IC-45's hypotheses for the chart densities of the pairs' conjugate flows** (CP-M.3): the
ball solutions are DifferentialGeometry solutions on `[-r², r²]` (`hS`, `hslab`, `hreg`), and on
the convergence window `((-r² + r²/3)/2, r²/3)` the densities `chartFlowDensity … i` are smooth,
solve `-∂_σ u = Δu - Ru`, are nonnegative, and have total mass at most `1` on the base ball, for
every index `i`. -/
theorem chartFlowDensity_spec {n : ℕ} {r α : ℝ} (hr : 0 < r) {φ₀ : ℕ → ℕ}
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (tk k)).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes) :
    (∀ i, IsSolutionOn (toSolutionOn
      (ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
        (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
        (pow_pos hr 2)).base.metric
      (RealTimeInterval.closed (-(r ^ 2)) (r ^ 2) (neg_le_self (pow_pos hr 2).le)))) ∧
    Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ⊆
      (RealTimeInterval.closed (-(r ^ 2)) (r ^ 2) (neg_le_self (pow_pos hr 2).le)).carrier ∧
    Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ⊆
      (RealTimeInterval.closed (-(r ^ 2)) (r ^ 2) (neg_le_self (pow_pos hr 2).le)).regular ∧
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (chartFlowDensity ψ hn yk tk hwk i))
      (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ univ)) ∧
    (∀ i, ∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x,
      HasDerivAt (fun σ' => chartFlowDensity ψ hn yk tk hwk i σ' x)
        (-(laplacian (LeviCivita ((ballSolution
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ))
          ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) (chartFlowDensity ψ hn yk tk hwk i σ) x -
          metricScalarAt ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) x * chartFlowDensity ψ hn yk tk hwk i σ x)) σ) ∧
    (∀ i, ∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x,
      0 ≤ chartFlowDensity ψ hn yk tk hwk i σ x) ∧
    (∀ i, ∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3),
      ∫⁻ x, ENNReal.ofReal (chartFlowDensity ψ hn yk tk hwk i σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r)
          ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
            (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) ≤ ENNReal.ofReal 1) := by
  have key := fun i => (ψ i).ballFun_chartConjugateDensity_spec
    (Ioo_subset_times_of_window tk hwk i) ordConnected_Ioo
    ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow
      (Ioo_subset_times_of_window tk hwk i)) (hn i) (yk i) (tk i) hr
    (Ioo_add_subset_window le_rfl le_rfl (tk i))
    fun _ hσ => (hwk i (Ioo_subset_Icc_self (Ioo_add_subset_window le_rfl le_rfl (tk i) hσ))).1
  exact ⟨fun i => isSolutionOn_ballSolution (pow_pos hr 2) (hb i).isRicciFlowOn,
    ChartFlowLimit.Icc_window_subset_carrier r, ChartFlowLimit.Ioo_window_subset_regular r,
    fun i => (key i).1, fun i => (key i).2.1, fun i => (key i).2.2.1, fun i => (key i).2.2.2⟩

end Density

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map
