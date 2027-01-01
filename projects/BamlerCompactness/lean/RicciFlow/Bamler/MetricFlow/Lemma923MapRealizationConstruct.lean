/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonPacking
import DifferentialGeometry.Geometry.Comparison.LocalDistanceComparison
import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDim
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationSmooth

/-!
# The realization of Lemma 9.23 from regular charts

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5476–5540).
The proof fixes, around the points `x_i` of Definition 9.20, time-preserving embeddings
`φ_i : M' × I' → R^i` from regular charts, passes to a subsequence along which the pulled-back
metrics converge (Hamilton) and the convergence of the pairs is time-wise off a null set, and then
shrinks `M'` and `I'` ("after shrinking `r_*`"). This file constructs that data, the structure
`Lemma923Map.Realization` of `Lemma923MapRealization` (checkpoint CP-1b of the plan for the limit
map `φ_∞`), from regular charts of `X^i` through `x_i` with the bounds of Definition 9.20 whose
time intervals are neighbourhoods of `[t(x_i) - r², t(x_i) + r²]` (the chart window).

## Main definitions

- `ChartFlow.distortionFactor n`: the factor `√(exp(4n²))` by which distances distort over a time
  span `2r²` under `|Rm| ≤ r⁻²` (`riemannianBallOf_subset_of_curvDerivNorm_le`).
- `ChartFlowLimit c hr r₁ R₁`: the type of local flow limits of chart flows `c i` restricted to
  their base balls and shifted by their base times (the output of
  `exists_localFlowLimit_of_chartFlows`).
- `ChartFlow.captureRadius n r r₁`: a radius such that, at every time of the window `[-r², r²]`
  around the base time, the chart ball of this radius about the base point is captured by the
  limit domain.
- `ChartFlowLimit.toChart L k`: the map `uncast ∘ val ∘ L.domainMap k` of the limit domain into the
  `k`-th chart, for a local flow limit of chart flows transported along `ChartFlow.castDim`.
- `Lemma923Map.Realization.IsChartRealization ψ hn yk D` (R-AIR7 A1): `D` is the realization of the
  chart data `(φ₀, ψ, yk)`: `idx = φ₀ ∘ L.sub`, the chart triples (`Realization.chartTriple`,
  `Lemma923MapRealizationSmooth`) are `(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)`, and `D` is smooth
  (`Realization.IsSmooth`).

## Main results

- `ChartFlow.Bounds.riemannianBallOf_subset`: distance distortion within the chart window, for a
  chart flow with the bounds of Definition 9.20.
- `Lemma923Map.exists_space_riemannianEDistOf_pullback_lt`: for any local flow limit, a relatively
  compact open neighbourhood of the centre whose closure is, for all large `k`, within any
  prescribed distance of the centre for the pulled-back metrics at the terminal time (`C⁰`
  convergence on a compact ball and a first-exit comparison of distances).
- `ChartFlowLimit.exists_domainMap_eq_of_riemannianEDistOf_lt`: chart balls of radius
  `captureRadius` about the base point, at every time of the window, lie in the image of the limit
  domain (the terminal capture ball and distance distortion).
- `ChartFlowLimit.exists_room`: **uniform room.** There are a relatively compact open neighbourhood
  `M'` of the centre and `ρ₀ ∈ (0, r]` such that, for all large `k`, at every time of the window and
  about the image of every point of the closure of `M'`, the chart ball of radius `3ρ₀` lies in the
  image of the limit domain and in the base ball.
- `ChartFlowLimit.riemannianEDistOf_pullback_eq`: chart balls of radius `ρ` inside the image of the
  domain (with room `3ρ`) lift isometrically: chart distances from the centre of the ball are the
  distances of the pulled-back metrics.
- `ChartFlowLimit.isLocalDiffeomorph_toChart`, `ChartFlowLimit.injective_toChart`,
  `ChartFlowLimit.inner_toChart`: **the metric identity of the chart map**: `toChart k` is an
  injective local diffeomorphism, and the chart metric at `σ + t_k` pulled back by `toChart k` is
  `L.pullback k σ` (through `ChartFlowLimit.inner_mfderiv_val_domainMap`).
- `Realization.IsChartRealization.of_chartTriple_eq`: the link of the chart triples alone gives a
  chart realization; `Realization.IsChartRealization.restrict`, `.shrink`, `.dim_eq`,
  `.isOpenEmbedding_toCarrier`, `.measurableEmbedding_toCarrier`: chart realizations pass to further
  subsequences and to shrunken realizations, their charts have dimension `n`, and their maps into
  the charts are open (and measurable) embeddings.
- `Lemma923Map.exists_chartRealization_of_chartFlows`: **the chart realization from chart data**
  (status P): the realization, whose charts have the dimension `n` of the chart data, is the
  chart realization of the chart data (`Realization.IsChartRealization`: `idx = φ₀ ∘ L.sub`, the
  chart triples are `(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)`, and the metric identity).
- `Lemma923Map.exists_realization_of_chartFlows`: **the realization from chart data** (status P),
  whose charts have the dimension `n` of the chart data (a corollary).
- `Witness.exists_realization_of_chartFlows_window`: **the realization from a witness** of smooth
  convergence at `x_∞` with `t(x_∞) < sup I^∞`, given regular charts of a fixed dimension `n` (every
  `n`, including `0`) through a subsequence of the `x_i`, with the bounds of Definition 9.20 and the
  chart window; the charts of the realization have dimension `n`. The chart data is an explicit
  hypothesis; it is the conclusion of the chart-window lemma of the integration lead
  (`Witness.exists_chartFlows_window`, conditional on `UnscathedChartRealizationK`).
- `Witness.exists_dim_realization_of_exists_chartFlows_window`: the same with the dimension
  existential, as produced by the chart-window lemma, in every dimension.
- `Witness.exists_chartRealization_of_chartFlows_window`,
  `Witness.exists_dim_chartRealization_of_exists_chartFlows_window`: the same with the chart data
  and the chart realization exported.

## Deviations from the paper

The neighbourhood `M'` is not a ball `B(0, r_*)` and its size is not quantitative in `α`: it is a
small metric ball of the limit about the centre (`exists_space_riemannianEDistOf_pullback_lt`). The
window `I'` is a short interval about `t(x_∞)` below a later time of `I^∞` (V-9). Every dimension
is allowed: dimension `0` uses the static-point local limit
(`exists_localFlowLimit_of_chartFlows_all`, IC-69).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

/-! ### Distance distortion in a chart flow -/

namespace ChartFlow

/-- **The distortion factor** `√(exp(4n²))`: under `|Rm| ≤ r⁻²` over a time span `2r²` in
dimension `n`, chart balls shrink by at most this factor (`Bounds.riemannianBallOf_subset`). -/
def distortionFactor (n : ℕ) : ℝ :=
  Real.sqrt (Real.exp (4 * (n : ℝ) ^ 2))

/-- The distortion factor is at least `1`. -/
theorem one_le_distortionFactor (n : ℕ) : 1 ≤ distortionFactor n := by
  rw [distortionFactor, Real.le_sqrt zero_le_one (Real.exp_pos _).le, one_pow]
  exact Real.one_le_exp (by positivity)

/-- The distortion factor is positive. -/
theorem distortionFactor_pos (n : ℕ) : 0 < distortionFactor n :=
  zero_lt_one.trans_le (one_le_distortionFactor n)

/-- **The capture radius** `min r₁ (r/(3Λ)) / Λ`, `Λ = distortionFactor n`: at every time of the
window `[t - r², t + r²]`, the chart ball of this radius about the base point is captured by a local
flow limit with capture radius `r₁` (`ChartFlowLimit.exists_domainMap_eq_of_riemannianEDistOf_lt`).
-/
def captureRadius (n : ℕ) (r r₁ : ℝ) : ℝ :=
  min r₁ (r / (3 * distortionFactor n)) / distortionFactor n

/-- The capture radius is positive. -/
theorem captureRadius_pos (n : ℕ) {r r₁ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) :
    0 < captureRadius n r r₁ := by
  have := distortionFactor_pos n
  unfold captureRadius
  exact div_pos (lt_min hr₁ (by positivity)) this

variable {n : ℕ}

/-- **Distance distortion within the chart window.** For a chart flow with the bounds of
Definition 9.20 at scale `r`, let `a, b ∈ [t - r², t + r²]` and let the ball `B_{g_a}(z, ρ)` lie in
the base ball `B_{g_t}(y, r)` (where `|Rm| ≤ r⁻²`). Then `B_{g_b}(z, ρ/Λ) ⊆ B_{g_a}(z, ρ)`,
`Λ = distortionFactor n`. -/
theorem Bounds.riemannianBallOf_subset {c : ChartFlow.{u} n} {r α : ℝ} (hb : c.Bounds r α)
    (hr : 0 < r) {a b : ℝ} (ha : a ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2))
    (hb' : b ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2)) (z : c.Carrier) {ρ : ℝ}
    (hρ : riemannianBallOf (c.metric a) z ρ ⊆ riemannianBallOf (c.metric c.time) c.point r) :
    riemannianBallOf (c.metric b) z (ρ / distortionFactor n) ⊆
      riemannianBallOf (c.metric a) z ρ := by
  have h := ChartCutoff.riemannianBallOf_subset_of_curvDerivNorm_le c.metric hb.isRicciFlowOn
    (by nlinarith [pow_pos hr 2] : c.time - r ^ 2 < c.time + r ^ 2) subset_rfl ha hb' z
    (K := (r ^ 2)⁻¹) fun x hx σ hσ => hb.curvature σ hσ x (hρ hx)
  have hQ : Real.sqrt (Real.exp (2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2 *
      (r ^ 2)⁻¹) * (c.time + r ^ 2 - (c.time - r ^ 2)))) = distortionFactor n := by
    rw [finrank_euclideanSpace_fin, distortionFactor]
    congr 2
    field_simp
    ring
  rwa [hQ] at h

/-- The base time lies in the chart window. -/
theorem time_mem_Icc (c : ChartFlow.{u} n) (r : ℝ) :
    c.time ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2) :=
  ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

/-- The terminal time `t + r²/3` of the local limit lies in the chart window. -/
theorem terminal_mem_Icc (c : ChartFlow.{u} n) (r : ℝ) :
    r ^ 2 / 3 + c.time ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2) :=
  ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

/-- **Balls about the base point at the terminal time of radius `r/Λ` lie in the base ball.** -/
theorem Bounds.riemannianBallOf_terminal_subset {c : ChartFlow.{u} n} {r α : ℝ}
    (hb : c.Bounds r α) (hr : 0 < r) :
    riemannianBallOf (c.metric (r ^ 2 / 3 + c.time)) c.point (r / distortionFactor n) ⊆
      riemannianBallOf (c.metric c.time) c.point r :=
  hb.riemannianBallOf_subset hr (c.time_mem_Icc r) (c.terminal_mem_Icc r) c.point subset_rfl

/-- **Balls about the base point at a time of the window of radius `r/Λ` lie in the base ball.** -/
theorem Bounds.riemannianBallOf_window_subset {c : ChartFlow.{u} n} {r α : ℝ}
    (hb : c.Bounds r α) (hr : 0 < r) {b : ℝ} (hb' : b ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2)) :
    riemannianBallOf (c.metric b) c.point (r / distortionFactor n) ⊆
      riemannianBallOf (c.metric c.time) c.point r :=
  hb.riemannianBallOf_subset hr (c.time_mem_Icc r) hb' c.point subset_rfl

/-- `min r₁ (r/(3Λ)) ≤ r/Λ`. -/
theorem min_le_div_distortionFactor (r r₁ : ℝ) (hr : 0 < r) :
    min r₁ (r / (3 * distortionFactor n)) ≤ r / distortionFactor n :=
  (min_le_right _ _).trans (div_le_div_of_nonneg_left hr.le (distortionFactor_pos n)
    (by linarith [distortionFactor_pos n]))

/-- **Balls about the base point at a time of the window of radius `captureRadius` lie in the
terminal ball of radius `min r₁ (r/(3Λ))`.** -/
theorem Bounds.riemannianBallOf_captureRadius_subset {c : ChartFlow.{u} n} {r α : ℝ}
    (hb : c.Bounds r α) (hr : 0 < r) (r₁ : ℝ) {b : ℝ}
    (hb' : b ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2)) :
    riemannianBallOf (c.metric b) c.point (captureRadius n r r₁) ⊆
      riemannianBallOf (c.metric (r ^ 2 / 3 + c.time)) c.point
        (min r₁ (r / (3 * distortionFactor n))) :=
  hb.riemannianBallOf_subset hr (c.terminal_mem_Icc r) hb' c.point
    ((riemannianBallOf_mono _ _ (min_le_div_distortionFactor r r₁ hr)).trans
      (hb.riemannianBallOf_terminal_subset hr))

/-! ### Transport along `castDim` -/

variable {d : ℕ}

/-- The transport along `castDim` preserves the compactness of closures of balls. -/
theorem isCompact_closure_riemannianBallOf_uncast (h : d = n) (c : ChartFlow.{u} d) (w ρ : ℝ)
    (a : (c.castDim h).Carrier) :
    IsCompact (closure (riemannianBallOf (c.metric w) (c.uncast h a) ρ)) ↔
      IsCompact (closure (riemannianBallOf ((c.castDim h).metric w) a ρ)) := by
  subst h
  rfl

/-- The transport along `castDim` of a statement about the points of a ball and their distances to
the centre. -/
theorem forall_riemannianEDistOf_uncast_iff (h : d = n) (c : ChartFlow.{u} d) (w ρ : ℝ)
    (a : (c.castDim h).Carrier) (Q : c.Carrier → ℝ≥0∞ → Prop) :
    (∀ z, riemannianEDistOf (c.metric w) (c.uncast h a) z < ENNReal.ofReal ρ →
        Q z (riemannianEDistOf (c.metric w) (c.uncast h a) z)) ↔
      ∀ z, riemannianEDistOf ((c.castDim h).metric w) a z < ENNReal.ofReal ρ →
        Q (c.uncast h z) (riemannianEDistOf ((c.castDim h).metric w) a z) := by
  subst h
  rfl

/-- The transport along `castDim` of a curvature bound on a parabolic neighbourhood. -/
theorem curvDerivNorm_le_of_mem_parabolicNbhd_uncast (h : d = n) (c : ChartFlow.{u} d)
    (a : (c.castDim h).Carrier) {w ρ τ K : ℝ}
    (hK : ∀ σ ∈ uIcc w (w + τ), ∀ x ∈ riemannianBallOf ((c.castDim h).metric w) a ρ,
      curvDerivNorm 0 ((c.castDim h).metric σ) x ≤ K) :
    ∀ z ∈ Bamler.StdParabolic.parabolicNbhd c.metric (c.uncast h a) w ρ τ,
      curvDerivNorm 0 (c.metric z.1) z.2 ≤ K := by
  subst h
  rintro ⟨σ, x⟩ ⟨hσ, hx⟩
  exact hK σ hσ x hx

end ChartFlow

/-! ### A neighbourhood of the centre that stays close for the pulled-back metrics -/

namespace Lemma923Map

section Space

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t}

/-- **A neighbourhood of the centre that stays close for the pulled-back metrics.** For a local
flow limit `L` and `δ > 0` there are a relatively compact open neighbourhood `M'` of the centre in
the limit domain and `N` such that, for `k ≥ N`, every point of the closure of `M'` is within `δ`
of the centre for the pulled-back metric at the terminal time.

(`M'` is a small ball of the terminal limit metric; on a compact ball the pulled-back metrics are
at most `4` times the limit metric for large `k`, so their distances are at most twice the limit
distances, by a first-exit argument in the open ball.) -/
theorem exists_space_riemannianEDistOf_pullback_lt (L : LocalFlowLimit g y hst r R) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ space : Set L.domain, IsOpen space ∧ IsCompact (closure space) ∧
      (⟨L.center, L.center_mem⟩ : L.domain) ∈ space ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ closure space,
        riemannianEDistOf (L.pullback k t) ⟨L.center, L.center_mem⟩ p < ENNReal.ofReal δ := by
  set O : L.domain := ⟨L.center, L.center_mem⟩ with hO
  set h₀ := L.metric.restrictOpen L.domain with hh₀
  obtain ⟨ρ₁, hρ₁, hKc, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds h₀ O univ_mem
  obtain ⟨N, hN⟩ := L.tendsto _ hKc 0 3 (by norm_num)
  set δ' := min (δ / 8) (ρ₁ / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'1 : δ' ≤ δ / 8 := min_le_left _ _
  have hδ'2 : δ' ≤ ρ₁ / 2 := min_le_right _ _
  let U : TopologicalSpace.Opens L.domain :=
    ⟨riemannianBallOf h₀ O ρ₁, isOpen_riemannianBallOf _ _ _⟩
  have hcl : closure (riemannianBallOf h₀ O δ') ⊆ riemannianClosedBallOf h₀ O δ' :=
    closure_minimal (fun x hx => show riemannianEDistOf h₀ O x ≤ ENNReal.ofReal δ' from
      le_of_lt (show riemannianEDistOf h₀ O x < ENNReal.ofReal δ' from hx))
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  refine ⟨riemannianBallOf h₀ O δ', isOpen_riemannianBallOf _ _ _, ?_, ?_, N,
    fun k hk p hp => ?_⟩
  · exact hKc.of_isClosed_subset isClosed_closure (hcl.trans
      (riemannianClosedBallOf_mono _ _ (by linarith)))
  · change riemannianEDistOf h₀ O O < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hδ'pos
  · have hp' : riemannianEDistOf h₀ O p ≤ ENNReal.ofReal δ' := hcl hp
    have hlt2 : riemannianEDistOf h₀ O p < ENNReal.ofReal (2 * δ') :=
      hp'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    have hpU : p ∈ U := hlt2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have hOU : O ∈ U := by
      change riemannianEDistOf h₀ O O < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hρ₁
    have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
    have : RegularSpace U := inferInstance
    have hcmp : ∀ (z : U) (v : TangentSpace 𝓘(ℝ, E) z),
        (1 / 2 : ℝ) ^ 2 * ((L.pullback k t).restrictOpen U).inner z v v ≤
          (h₀.restrictOpen U).inner z v v := by
      intro z v
      have hzK : (z : L.domain) ∈ riemannianClosedBallOf h₀ O ρ₁ :=
        show riemannianEDistOf h₀ O z ≤ ENNReal.ofReal ρ₁ from
          le_of_lt (show riemannianEDistOf h₀ O z < ENNReal.ofReal ρ₁ from z.2)
      have h1 := derivNorm_le_sup hKc (le_refl 0) (L.pullback k t) (L.limit t) h₀ hzK
      have h2 := hN k hk t ⟨midpoint_le hst, le_rfl⟩
      rw [L.limit_terminal] at h1 h2
      have hb := (Geometry.Metric.inner_bounds_of_metricDerivNorm_le h₀ (L.pullback k t) z
        (h1.trans h2.le) v).2
      change (1 / 2 : ℝ) ^ 2 * (L.pullback k t).inner z v v ≤ h₀.inner z v v
      nlinarith
    have hrestr : riemannianEDistOf (h₀.restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩ <
        ENNReal.ofReal (2 * δ') :=
      Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset h₀ U
        ⟨O, hOU⟩ ⟨p, hpU⟩ (riemannianBallOf_mono _ _ (by linarith)) hlt2
    have hcomp := Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
      ((L.pullback k t).restrictOpen U) (h₀.restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩ (c := 1 / 2)
      (R := 4 * δ') (by norm_num) (fun z _ v => hcmp z v)
      (by rw [show (1 / 2 : ℝ) * (4 * δ') = 2 * δ' by ring]; exact hrestr)
    have hreal : (riemannianEDistOf (h₀.restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩).toReal < 2 * δ' :=
      ENNReal.toReal_lt_of_lt_ofReal hrestr
    calc riemannianEDistOf (L.pullback k t) O p
        ≤ riemannianEDistOf ((L.pullback k t).restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩ :=
          riemannianEDistOf_le_restrictOpen _ U ⟨O, hOU⟩ ⟨p, hpU⟩
      _ ≤ _ := hcomp
      _ < ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_lt_ofReal_iff hδ, div_lt_iff₀ (by norm_num)]
          linarith

end Space

end Lemma923Map

/-! ### Local flow limits of chart flows -/

/-- **The local flow limits of chart flows**: local flow limits of the chart flows `c i` restricted
to their base balls `B_{g_i(t_i)}(y_i, r)` and shifted by their base times, `σ ↦ g_i(σ + t_i)`, on
the window `[-r², r²/3]` (convergence on `[-r²/3, r²/3]`), with capture radius `r₁` and ball radius
`R₁` (the output type of `exists_localFlowLimit_of_chartFlows`). -/
abbrev ChartFlowLimit {n : ℕ} (c : ℕ → ChartFlow.{u} n) {r : ℝ} (hr : 0 < r) (r₁ R₁ : ℝ) :=
  LocalFlowLimit (M := fun i => baseBall (c i).metric (c i).time (c i).point r)
    (fun i => (ballSolution (c i).metric (c i).time (c i).point r (r ^ 2)
      (pow_pos hr 2)).base.metric)
    (fun i => baseBallCenter (c i).metric (c i).time (c i).point hr)
    (neg_lt_div_three (pow_pos hr 2)) r₁ R₁

namespace ChartFlowLimit

open ChartFlow

variable {n : ℕ} {c : ℕ → ChartFlow.{u} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}

/-- `toNNReal (3a) / 3 = toNNReal a`. -/
private theorem toNNReal_three_mul_div_three (a : ℝ) :
    (Real.toNNReal (3 * a) / 3 : ℝ≥0) = Real.toNNReal a := by
  rw [Real.toNNReal_mul (by norm_num), Real.toNNReal_ofNat, mul_div_cancel_left₀ _ (by norm_num)]

/-- **Capture at every time of the window.** For a local flow limit of chart flows with the bounds
of Definition 9.20, at every time `w` of the window `[t_k - r², t_k + r²]` of the `k`-th chart,
every point within `captureRadius n r r₁` of the base point for `g(w)` is the image of a point of
the limit domain. (It lies in the terminal ball of radius `min r₁ (r/(3Λ))`, where the distances
of the base ball and of the chart agree, so it lies in the captured closed `r₁`-ball.) -/
theorem exists_domainMap_eq_of_riemannianEDistOf_lt (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr r₁ R₁) (k : ℕ) {w : ℝ}
    (hw : w ∈ Icc ((c (L.sub k)).time - r ^ 2) ((c (L.sub k)).time + r ^ 2))
    {x : (c (L.sub k)).Carrier}
    (hx : riemannianEDistOf ((c (L.sub k)).metric w) (c (L.sub k)).point x <
      ENNReal.ofReal (captureRadius n r r₁)) :
    ∃ q : L.domain, (L.domainMap k q : (c (L.sub k)).Carrier) = x := by
  have hΛ0 : 0 < distortionFactor n := distortionFactor_pos n
  have hx1 := (hb (L.sub k)).riemannianBallOf_captureRadius_subset hr r₁ hw hx
  have h3 : 3 * (r / (3 * distortionFactor n)) = r / distortionFactor n := by field_simp
  have hball : riemannianBallOf ((c (L.sub k)).metric (r ^ 2 / 3 + (c (L.sub k)).time))
      (c (L.sub k)).point (3 * (r / (3 * distortionFactor n))) ⊆
        baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r := by
    rw [h3]
    exact (hb (L.sub k)).riemannianBallOf_terminal_subset hr
  have hle : min r₁ (r / (3 * distortionFactor n)) ≤ 3 * (r / (3 * distortionFactor n)) := by
    have : 0 ≤ r / (3 * distortionFactor n) := by positivity
    linarith [min_le_right r₁ (r / (3 * distortionFactor n))]
  have hxB : x ∈ baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r :=
    hball (riemannianBallOf_mono _ _ hle hx1)
  have heq := Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_ball_subset
    ((c (L.sub k)).metric (r ^ 2 / 3 + (c (L.sub k)).time))
    (baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r)
    (c (L.sub k)).point (Real.toNNReal (3 * (r / (3 * distortionFactor n)))) hball
    (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr) ⟨x, hxB⟩
    (by
      rw [toNNReal_three_mul_div_three]
      exact (riemannianEDistOf_self _ _).trans_lt
        (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (by positivity))))
    (by
      rw [toNNReal_three_mul_div_three]
      exact hx1.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hx' : (⟨x, hxB⟩ : baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r) ∈
      riemannianClosedBallOf ((ballSolution (c (L.sub k)).metric (c (L.sub k)).time
        (c (L.sub k)).point r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
        (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr) r₁ := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [ballSolution_metric, heq]
    exact hx1.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨_, ⟨q, hq, rfl⟩, hqx⟩ := L.closedBall_subset k hx'
  exact ⟨⟨q, hq⟩, congrArg Subtype.val hqx⟩

/-- **Uniform room.** For a local flow limit of chart flows with the bounds of Definition 9.20 and
capture radius `r₁ > 0`, there are a relatively compact open neighbourhood `M'` of the centre of the
limit domain, a radius `ρ₀ ∈ (0, r]` and `N` such that, for `k ≥ N`, at every time `w` of the window
`[t_k - r², t_k + r²]` of the `k`-th chart and for every point `p` of the closure of `M'`, the ball
`B_{g(w)}(φ_k(p), 3ρ₀)` lies in the image of the limit domain and in the base ball. -/
theorem exists_room (hb : ∀ i, (c i).Bounds r α) (L : ChartFlowLimit c hr r₁ R₁)
    (hr₁ : 0 < r₁) :
    ∃ space : Set L.domain, IsOpen space ∧ IsCompact (closure space) ∧
      (⟨L.center, L.center_mem⟩ : L.domain) ∈ space ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Icc ((c (L.sub k)).time - r ^ 2) ((c (L.sub k)).time + r ^ 2),
        ∀ p ∈ closure space,
          riemannianBallOf ((c (L.sub k)).metric w) (L.domainMap k p) (3 * ρ₀) ⊆
            range (fun q => (L.domainMap k q : (c (L.sub k)).Carrier)) ∩
              riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point r := by
  have hΛ0 : 0 < distortionFactor n := distortionFactor_pos n
  have hΛ1 : 1 ≤ distortionFactor n := one_le_distortionFactor n
  have hε0 : 0 < captureRadius n r r₁ := captureRadius_pos n hr hr₁
  have hA0 : 0 ≤ min r₁ (r / (3 * distortionFactor n)) := (lt_min hr₁ (by positivity)).le
  have hεr : captureRadius n r r₁ ≤ r / distortionFactor n :=
    (div_le_self hA0 hΛ1).trans (min_le_div_distortionFactor r r₁ hr)
  obtain ⟨space, hso, hsc, hcs, N, hN⟩ := Lemma923Map.exists_space_riemannianEDistOf_pullback_lt L
    (δ := captureRadius n r r₁ / 2 / distortionFactor n) (by positivity)
  refine ⟨space, hso, hsc, hcs, min r (captureRadius n r r₁ / 6),
    lt_min hr (by positivity), min_le_left _ _, N, fun k hk w hw p hp => ?_⟩
  -- the image of `p` is close to the base point at the terminal time
  have h1 : (L.domainMap k p : (c (L.sub k)).Carrier) ∈ riemannianBallOf
      ((c (L.sub k)).metric (r ^ 2 / 3 + (c (L.sub k)).time)) (c (L.sub k)).point
      (captureRadius n r r₁ / 2 / distortionFactor n) := by
    have h := Lemma923Map.riemannianEDistOf_domainMap_le L k (r ^ 2 / 3)
      ⟨L.center, L.center_mem⟩ p
    rw [Lemma923Map.domainMap_center] at h
    exact h.trans_lt (hN k hk p hp)
  -- and so at the time `w`
  have hρ : riemannianBallOf ((c (L.sub k)).metric w) (c (L.sub k)).point
      (captureRadius n r r₁ / 2) ⊆
        riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point r :=
    (riemannianBallOf_mono _ _ ((half_le_self hε0.le).trans hεr)).trans
      ((hb (L.sub k)).riemannianBallOf_window_subset hr hw)
  have h2 : riemannianEDistOf ((c (L.sub k)).metric w) (c (L.sub k)).point (L.domainMap k p) <
      ENNReal.ofReal (captureRadius n r r₁ / 2) :=
    (hb (L.sub k)).riemannianBallOf_subset hr hw ((c (L.sub k)).terminal_mem_Icc r)
      (c (L.sub k)).point hρ h1
  intro z hz
  have hz' : riemannianEDistOf ((c (L.sub k)).metric w) (c (L.sub k)).point z <
      ENNReal.ofReal (captureRadius n r r₁) := by
    calc riemannianEDistOf ((c (L.sub k)).metric w) (c (L.sub k)).point z
        ≤ riemannianEDistOf ((c (L.sub k)).metric w) (c (L.sub k)).point (L.domainMap k p) +
            riemannianEDistOf ((c (L.sub k)).metric w) (L.domainMap k p) z :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (captureRadius n r r₁ / 2) +
            ENNReal.ofReal (3 * min r (captureRadius n r r₁ / 6)) :=
          ENNReal.add_lt_add h2 hz
      _ ≤ ENNReal.ofReal (captureRadius n r r₁) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (by linarith [min_le_right r (captureRadius n r r₁ / 6)])
  exact ⟨exists_domainMap_eq_of_riemannianEDistOf_lt hb L k hw hz',
    (hb (L.sub k)).riemannianBallOf_window_subset hr hw (riemannianBallOf_mono _ _ hεr hz')⟩

/-- **Isometric lift of chart balls.** Let the chart ball `B_{g(w)}(φ_k(p), 3ρ)` lie in the image of
the limit domain. Then every point `z` of `B_{g(w)}(φ_k(p), ρ)` is the image `φ_k(q)` of a point `q`
of the domain, and the distance of `p` and `q` for the pulled-back metric at the shifted time
`w - t_k` is the chart distance of `φ_k(p)` and `z`. -/
theorem riemannianEDistOf_pullback_eq (L : ChartFlowLimit c hr r₁ R₁) (k : ℕ) {w ρ : ℝ}
    (hρ : 0 < ρ) (p : L.domain)
    (hroom : riemannianBallOf ((c (L.sub k)).metric w) (L.domainMap k p) (3 * ρ) ⊆
      range (fun q => (L.domainMap k q : (c (L.sub k)).Carrier)))
    {z : (c (L.sub k)).Carrier}
    (hz : riemannianEDistOf ((c (L.sub k)).metric w) (L.domainMap k p) z < ENNReal.ofReal ρ) :
    ∃ q : L.domain, (L.domainMap k q : (c (L.sub k)).Carrier) = z ∧
      riemannianEDistOf (L.pullback k (w - (c (L.sub k)).time)) p q =
        riemannianEDistOf ((c (L.sub k)).metric w) (L.domainMap k p) z := by
  obtain ⟨q, hq⟩ := hroom (hz.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
    (by linarith)))
  have hq' : (L.domainMap k q : (c (L.sub k)).Carrier) = z := hq
  refine ⟨q, hq', ?_⟩
  have hR : (0 : ℝ≥0) < Real.toNNReal (3 * ρ) := Real.toNNReal_pos.2 (by linarith)
  have hamb : {x | riemannianEDistOf ((c (L.sub k)).metric w) (L.domainMap k p) x <
      (Real.toNNReal (3 * ρ) : ℝ≥0∞)} ⊆
        (baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r :
          Set (c (L.sub k)).Carrier) := by
    intro x hx
    obtain ⟨q', rfl⟩ := hroom hx
    exact (L.domainMap k q').2
  have hrange : {x | riemannianEDistOf (((c (L.sub k)).metric w).restrictOpen
      (baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r))
        (L.domainMap k p) x < (Real.toNNReal (3 * ρ) : ℝ≥0∞)} ⊆ range (L.domainMap k) := by
    intro x hx
    obtain ⟨q', hq''⟩ := hroom ((riemannianEDistOf_le_restrictOpen _ _ _ x).trans_lt hx)
    exact ⟨q', Subtype.ext hq''⟩
  have hres := Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_ball_subset
    ((c (L.sub k)).metric w)
    (baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r)
    (L.domainMap k p) (Real.toNNReal (3 * ρ)) hamb (L.domainMap k p) (L.domainMap k q)
    (by
      rw [toNNReal_three_mul_div_three, riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hρ)
    (by
      rw [toNNReal_three_mul_div_three, hq']
      exact hz)
  have hpull := Geometry.Metric.riemannianEDistOf_localPullMetric_eq_of_ball_subset
    (((c (L.sub k)).metric w).restrictOpen
      (baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r))
    (L.domainMap k) (L.isLocalDiffeomorph_domainMap k) (L.injective_domainMap k) p hR hrange q
    (by
      rw [hres, toNNReal_three_mul_div_three, hq']
      exact hz)
  have hpb : L.pullback k (w - (c (L.sub k)).time) =
      localPullMetric (((c (L.sub k)).metric w).restrictOpen
        (baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r))
        (L.domainMap k) (L.isLocalDiffeomorph_domainMap k) := by
    rw [L.pullback_eq_localPullMetric k]
    congr 1
    change ((c (L.sub k)).metric (w - (c (L.sub k)).time + (c (L.sub k)).time)).restrictOpen _ = _
    rw [sub_add_cancel]
  rw [hpb, hpull, hres, hq']

end ChartFlowLimit

/-! ### The maps of the limit domain into the charts -/

namespace ChartFlowLimit

section Inclusion

variable {n : ℕ} {c : ℕ → ChartFlow.{u} n} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ}

/-- **The metric identity of the inclusion of the limit domain into the chart**: the metric of the
`k`-th chart flow at `s = σ + t_k`, pulled back by `val ∘ L.domainMap k`, is `L.pullback k σ`. -/
theorem inner_mfderiv_val_domainMap (L : ChartFlowLimit c hr r₁ R₁) (k : ℕ) (σ : ℝ) {s : ℝ}
    (hs : s = σ + (c (L.sub k)).time) (p : L.domain)
    (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    ((c (L.sub k)).metric s).inner ((Subtype.val ∘ L.domainMap k) p)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (Subtype.val ∘ L.domainMap k) p a)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (Subtype.val ∘ L.domainMap k) p b) =
      (L.pullback k σ).inner p a b := by
  subst hs
  exact ((L.pullback_inner_domainMap k σ p a b).trans
    (ballSolution_inner_mfderiv _ _ _ _ _ _ _ (L.domainMap k) p a b)).symm

end Inclusion

section ToChart

variable {n : ℕ} {d : ℕ → ℕ} {cf : ∀ i, ChartFlow.{u} (d i)} {hn : ∀ i, d i = n}
  {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ}

/-- **The map of the limit domain into the `k`-th chart**: `uncast ∘ val ∘ L.domainMap k`, for a
local flow limit of chart flows `cf i` transported along `castDim` (the maps `toCarrier k` of the
realization built from chart data). -/
def toChart (L : ChartFlowLimit (fun i => (cf i).castDim (hn i)) hr r₁ R₁) (k : ℕ) :
    L.domain → (cf (L.sub k)).Carrier :=
  fun p => (cf (L.sub k)).uncast (hn (L.sub k))
    (L.domainMap k p : ((cf (L.sub k)).castDim (hn (L.sub k))).Carrier)

/-- The chart map is the composite `uncast ∘ val ∘ L.domainMap k`. -/
theorem toChart_eq_comp (L : ChartFlowLimit (fun i => (cf i).castDim (hn i)) hr r₁ R₁) (k : ℕ) :
    L.toChart k = (cf (L.sub k)).uncast (hn (L.sub k)) ∘ (Subtype.val ∘ L.domainMap k) :=
  rfl

/-- **The chart map sends the centre to the base point** (R-AIR11 A2): `toChart k` maps the
centre of the limit domain to the base point of the chart flow `cf (L.sub k)`. For the chart
flows `(ψ i).toChartFlow (yk i) t_i` of chart data this base point is `yk (L.sub k)`. -/
theorem toChart_center (L : ChartFlowLimit (fun i => (cf i).castDim (hn i)) hr r₁ R₁) (k : ℕ) :
    L.toChart k ⟨L.center, L.center_mem⟩ = (cf (L.sub k)).point := by
  change (cf (L.sub k)).uncast (hn (L.sub k))
    (L.domainMap k ⟨L.center, L.center_mem⟩ :
      ((cf (L.sub k)).castDim (hn (L.sub k))).Carrier) = _
  rw [Lemma923Map.domainMap_center]
  exact ChartFlow.uncast_point _ _

/-- **The chart map is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_toChart (L : ChartFlowLimit (fun i => (cf i).castDim (hn i)) hr r₁ R₁)
    (k : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 (d (L.sub k))) ∞ (L.toChart k) :=
  isLocalDiffeomorph_comp (ChartFlow.isLocalDiffeomorph_uncast _ _)
    (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _) (L.isLocalDiffeomorph_domainMap k))

/-- **The chart map is injective.** -/
theorem injective_toChart (L : ChartFlowLimit (fun i => (cf i).castDim (hn i)) hr r₁ R₁)
    (k : ℕ) : Function.Injective (L.toChart k) :=
  (ChartFlow.injective_uncast _ _).comp (Subtype.val_injective.comp (L.injective_domainMap k))

/-- **The metric identity of the chart map** (R-AIR7 A1, chart level): the metric of the `k`-th
chart flow at `s = σ + t_k`, pulled back by `toChart k`, is `L.pullback k σ`. -/
theorem inner_toChart (L : ChartFlowLimit (fun i => (cf i).castDim (hn i)) hr r₁ R₁) (k : ℕ)
    (σ : ℝ) {s : ℝ} (hs : s = σ + (cf (L.sub k)).time) (p : L.domain)
    (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    ((cf (L.sub k)).metric s).inner (L.toChart k p)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 (d (L.sub k))) (L.toChart k) p a)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 (d (L.sub k))) (L.toChart k) p b) =
      (L.pullback k σ).inner p a b :=
  (ChartFlow.inner_mfderiv_uncast_comp (hn (L.sub k)) (cf (L.sub k)) s
    (Subtype.val ∘ L.domainMap k) p a b).trans
    (L.inner_mfderiv_val_domainMap k σ
      (hs.trans (congrArg (σ + ·) (ChartFlow.time_cast _ _).symm)) p a b)

end ToChart

end ChartFlowLimit

/-! ### Chart realizations -/

namespace Lemma923Map.Realization

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **`D` is the chart realization of the chart data `(φ₀, ψ, yk)`** (R-AIR7 A1): for regular
charts `ψ k` of `X^{φ₀ k}` of dimension `n` with chart points `yk k`, and a local flow limit `L`
of their chart flows at the times `t(x_{φ₀ k})` transported along `castDim`, the realization `D`
of `L` (shifted by those times) has subsequence `idx = φ₀ ∘ L.sub`, chart triples
`(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)` (so `chart = ψ ∘ L.sub` and
`toCarrier = uncast ∘ val ∘ L.domainMap`, in the only type-correct form), and is smooth. -/
structure IsChartRealization {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier)
    {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
      hr r₁ R₁}
    (D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs) : Prop where
  /-- The subsequence is `φ₀ ∘ L.sub`. -/
  idx_eq : ∀ k, D.idx k = φ₀ (L.sub k)
  /-- The chart triples are those of the chart data. -/
  chartTriple_eq : ∀ k, D.chartTriple k = ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩
  /-- The realization is smooth (the metric identity). -/
  isSmooth : D.IsSmooth

variable {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **The link alone gives a chart realization**: if the chart triples of `D` are those of the
chart data, then `D` is smooth (`ChartFlowLimit.isLocalDiffeomorph_toChart` and
`ChartFlowLimit.inner_toChart` at `σ = w - t(x_{φ₀ (L.sub k)})`), so `D` is a chart
realization. -/
theorem IsChartRealization.of_chartTriple_eq
    (h : ∀ k, D.chartTriple k = ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩) :
    D.IsChartRealization ψ hn yk where
  idx_eq k := idx_eq_of_chartTriple_eq (h k)
  chartTriple_eq := h
  isSmooth := D.isSmooth_of_chartTriple_eq _ h fun k =>
    (D.tripleIsSmooth_mk_iff k _ _).2 ⟨L.isLocalDiffeomorph_toChart k, fun w _ p a b =>
      L.inner_toChart k (w - ((xs (φ₀ (L.sub k))).time : ℝ)) (sub_add_cancel _ _).symm p a b⟩

/-- Chart realizations pass to further subsequences (for the restricted local flow limit). -/
theorem IsChartRealization.restrict (h : D.IsChartRealization ψ hn yk) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) : (D.restrict ρ hρ).IsChartRealization ψ hn yk where
  idx_eq k := h.idx_eq (ρ k)
  chartTriple_eq k := h.chartTriple_eq (ρ k)
  isSmooth := h.isSmooth.restrict hρ

/-- Chart realizations pass to shrunken realizations. -/
theorem IsChartRealization.shrink (h : D.IsChartRealization ψ hn yk) {lo' hi' : ℝ}
    (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
    {space' : Set L.domain} (hopen : IsOpen space') (hsub : space' ⊆ D.space)
    (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).IsChartRealization ψ hn yk where
  idx_eq := h.idx_eq
  chartTriple_eq := h.chartTriple_eq
  isSmooth := h.isSmooth.shrink hlo hhi hT hopen hsub hc

/-- **The charts of a chart realization have dimension `n`.** -/
theorem IsChartRealization.dim_eq (h : D.IsChartRealization ψ hn yk) (k : ℕ) :
    (D.chart k).dim = n :=
  (dim_eq_of_chartTriple_eq (h.chartTriple_eq k)).trans (hn (L.sub k))

/-- The maps into the charts of a chart realization are open embeddings. -/
theorem IsChartRealization.isOpenEmbedding_toCarrier (h : D.IsChartRealization ψ hn yk)
    (k : ℕ) : IsOpenEmbedding (D.toCarrier k) :=
  h.isSmooth.isOpenEmbedding_toCarrier k

/-- **Shrinking, then restricting** a chart realization gives a chart realization (the shape
`(D.shrink …).restrict φ hφ` on which the mass input `MassPos` is stated). -/
theorem IsChartRealization.shrink_restrict (h : D.IsChartRealization ψ hn yk) {lo' hi' : ℝ}
    (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
    {space' : Set L.domain} (hopen : IsOpen space') (hsub : space' ⊆ D.space)
    (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    ((D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).restrict ρ hρ).IsChartRealization ψ hn
      yk :=
  (h.shrink hlo hhi hT hopen hsub hc).restrict hρ

/-- **Restricting, then shrinking** a chart realization gives a chart realization. -/
theorem IsChartRealization.restrict_shrink (h : D.IsChartRealization ψ hn yk) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) {lo' hi' : ℝ} (hlo : (D.restrict ρ hρ).lo ≤ lo')
    (hhi : hi' ≤ (D.restrict ρ hρ).hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
    {space' : Set (L.restrict ρ hρ).domain} (hopen : IsOpen space')
    (hsub : space' ⊆ (D.restrict ρ hρ).space)
    (hc : (⟨(L.restrict ρ hρ).center, (L.restrict ρ hρ).center_mem⟩ :
      (L.restrict ρ hρ).domain) ∈ space') :
    ((D.restrict ρ hρ).shrink lo' hi' hlo hhi hT space' hopen hsub hc).IsChartRealization ψ hn
      yk :=
  (h.restrict hρ).shrink hlo hhi hT hopen hsub hc

/-- **Transport along the link**: any property of the chart data's triple
`(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)` holds for the chart triple of a chart realization. -/
theorem IsChartRealization.transport_chartTriple (h : D.IsChartRealization ψ hn yk)
    (Φ : (Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier) → Prop) (k : ℕ)
    (hΦ : Φ ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩) : Φ (D.chartTriple k) :=
  (h.chartTriple_eq k) ▸ hΦ

/-- The components of an equality of dependent pairs over equal first components. -/
private theorem heq_and_heq_of_sigma_heq {β : ℕ → Type*} {γ : ∀ m, β m → Type*} {m m' : ℕ}
    (hm : m = m') {b : β m} {c : γ m b} {b' : β m'} {c' : γ m' b'}
    (h : HEq (⟨b, c⟩ : Σ x : β m, γ m x) (⟨b', c'⟩ : Σ x : β m', γ m' x)) :
    HEq b b' ∧ HEq c c' := by
  subst hm
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  exact ⟨HEq.rfl, hc⟩

/-- **The chart and the map into it, extracted** (R-AIR11 A2; proof from the review's consumer):
the `k`-th chart of a chart realization is `ψ (L.sub k)` and the map into it is `L.toChart k`,
as heterogeneous equalities (their types depend on `D.idx k = φ₀ (L.sub k)`). -/
theorem IsChartRealization.chart_heq_and_toCarrier_heq (h : D.IsChartRealization ψ hn yk)
    (k : ℕ) : HEq (D.chart k) (ψ (L.sub k)) ∧ HEq (D.toCarrier k) (L.toChart k) :=
  heq_and_heq_of_sigma_heq (β := fun m => (P (some m)).flow.RegularChart)
    (γ := fun m (φ : (P (some m)).flow.RegularChart) => L.domain → φ.Carrier) (h.idx_eq k)
    (Sigma.mk.inj_iff.1 (h.chartTriple_eq k)).2

section Measurable

open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- The maps into the charts of a chart realization are measurable embeddings (Borel
structures). -/
theorem IsChartRealization.measurableEmbedding_toCarrier (h : D.IsChartRealization ψ hn yk)
    (k : ℕ) : MeasurableEmbedding (D.toCarrier k) :=
  h.isSmooth.measurableEmbedding_toCarrier k

end Measurable

end Chart

end Lemma923Map.Realization

/-! ### The realization -/

namespace Lemma923Map

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- **The chart realization of Lemma 9.23 from chart data** (status P; R-AIR7 A1). In the setting
of Section 9.4, let points `x_i ∈ X^i` converge to `x_∞` within `𝔉` with `t(x_∞) < sup I^∞`, and
let `ψ_k` be regular charts of `X^{φ₀ k}` of dimension `n` through `x_{φ₀ k}` (chart point `y_k`)
whose chart flows satisfy the bounds of Definition 9.20 at scale `r` with volume `α`, and whose
time intervals are neighbourhoods of `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]`. Then the chart flows
have a local flow limit `L` (on their base balls, shifted by the base times `t(x_{φ₀ k})`) which is
realized in the flows (`Realization`): along a subsequence, on a shrunken window and neighbourhood,
with the maps of the limit domain into the charts `ψ` and uniform room `ρ₀`. The charts of the
realization have dimension `n`, and the realization is the chart realization of the chart data
(`Realization.IsChartRealization`): its subsequence is `φ₀ ∘ L.sub`, its chart triples are
`(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)`, and its maps into the charts are local
diffeomorphisms pulling the chart metrics back to the metrics of `L`. -/
theorem exists_chartRealization_of_chartFlows (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) {n : ℕ} {r α : ℝ} (hr : 0 < r)
    (hα : 0 < α) {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀)
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (ht : ∀ k, ((xs (φ₀ k)).time : ℝ) ∈ (ψ k).times)
    (happ : ∀ k, (ψ k).toSpaceTime (yk k, ⟨_, ht k⟩) = xs (φ₀ k))
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2),
      ∃ D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs,
        (∀ k, (D.chart k).dim = n) ∧ D.IsChartRealization ψ hn yk := by
  -- the chart flows and their local limit
  let cf : ∀ k, ChartFlow.{u} (ψ k).dim := fun k => (ψ k).toChartFlow (yk k) (xs (φ₀ k)).time
  let c : ℕ → ChartFlow.{u} n := fun k => (cf k).castDim (hn k)
  have hct (k : ℕ) : (c k).time = ((xs (φ₀ k)).time : ℝ) := ChartFlow.time_cast _ _
  obtain ⟨L₀⟩ := exists_localFlowLimit_of_chartFlows_all c hr hα hb
  -- the time-wise subsequence
  obtain ⟨κ, hκ, E, hE, htw⟩ := hS.exists_timewise (hφ₀.comp L₀.strictMono_sub)
  let L₁ := L₀.restrict κ hκ
  -- the neighbourhood `M'` and the uniform room
  obtain ⟨space, hso, hsc, hcs, ρ₀, hρ₀, hρ₀r, N₁, hroom⟩ :=
    ChartFlowLimit.exists_room hb L₁ (by have := terminalRadius_pos n hr; positivity)
  -- the window
  have hτ : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ J).1 hconv).1
  obtain ⟨lo, hi, hT, -, hbelow, hnone, hev⟩ :=
    hS.exists_window ((P none).subset xInf.time.2) hlt hτ (δ := r ^ 2 / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((hφ₀.comp L₁.strictMono_sub).tendsto_atTop.eventually hev)
  -- the tail
  have hshift : StrictMono (fun k : ℕ => k + max N₁ N₂) := fun a b h => Nat.add_lt_add_right h _
  let L := L₁.restrict (fun k => k + max N₁ N₂) hshift
  have hwin (k : ℕ) : Icc lo hi ⊆ (P (some (φ₀ (L.sub k)))).times ∧
      ∀ w ∈ Icc lo hi, |w - (xs (φ₀ (L.sub k))).time| < r ^ 2 / 3 :=
    hN₂ (k + max N₁ N₂) (le_add_left (le_max_right _ _))
  have hIcc (k : ℕ) {w : ℝ} (hw : w ∈ Icc lo hi) :
      w ∈ Icc ((c (L.sub k)).time - r ^ 2) ((c (L.sub k)).time + r ^ 2) := by
    have h := (hwin k).2 w hw
    rw [abs_lt] at h
    rw [hct]
    constructor <;> nlinarith [pow_pos hr 2]
  have hroomL (k : ℕ) {w : ℝ} (hw : w ∈ Ioo lo hi) (p : L.domain) (hp : p ∈ closure space) :
      riemannianBallOf ((c (L.sub k)).metric w) (L.domainMap k p) (3 * ρ₀) ⊆
        range (fun q => (L.domainMap k q : (c (L.sub k)).Carrier)) ∩
          riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point r :=
    hroom (k + max N₁ N₂) (le_add_left (le_max_left _ _)) w (hIcc k (Ioo_subset_Icc_self hw)) p hp
  -- the maps into the charts
  let toC : ∀ k, L.domain → (ψ (L.sub k)).Carrier := fun k p =>
    (cf (L.sub k)).uncast (hn (L.sub k)) (L.domainMap k p : (c (L.sub k)).Carrier)
  -- the fields
  have htimewise : ∀ t₀ ∈ I none \ E, ∀ ρ : ℕ → ℕ, StrictMono ρ →
      Setting (fun o => P (o.map ((fun k => φ₀ (L.sub k)) ∘ ρ)))
        (C.reindex (Option.map ((fun k => φ₀ (L.sub k)) ∘ ρ))) (J ∪ {t₀}) H := by
    intro t₀ ht₀ ρ hρ
    have hfeq : (fun k => φ₀ (L.sub k)) ∘ ρ =
        (φ₀ ∘ L₀.sub) ∘ κ ∘ ((fun k => k + max N₁ N₂) ∘ ρ) := rfl
    rw [hfeq]
    exact htw t₀ ht₀ _ (hshift.comp hρ)
  have hwindow : ∀ k, ∀ w ∈ Ioo lo hi,
      w - ((xs (φ₀ (L.sub k))).time : ℝ) ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) := by
    intro k w hw
    have h := (hwin k).2 w (Ioo_subset_Icc_self hw)
    rw [abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hopen : ∀ k, Icc lo hi ⊆ (ψ (L.sub k)).openTimes := by
    intro k w hw
    refine hwk (L.sub k) ?_
    have h := (hwin k).2 w hw
    rw [abs_lt] at h
    constructor <;> nlinarith [pow_pos hr 2]
  have hbase : ∀ k, ∃ h : ((xs (φ₀ (L.sub k))).time : ℝ) ∈ (ψ (L.sub k)).times,
      (ψ (L.sub k)).toSpaceTime (toC k ⟨L.center, L.center_mem⟩, ⟨_, h⟩) =
        xs (φ₀ (L.sub k)) := by
    intro k
    refine ⟨ht (L.sub k), ?_⟩
    have h1 : toC k ⟨L.center, L.center_mem⟩ = yk (L.sub k) := by
      change (cf (L.sub k)).uncast (hn (L.sub k))
        (L.domainMap k ⟨L.center, L.center_mem⟩ : (c (L.sub k)).Carrier) = _
      rw [domainMap_center]
      exact ChartFlow.uncast_point _ _
    rw [h1]
    exact happ (L.sub k)
  have hdist : ∀ k, ∀ w ∈ Ioo lo hi, ∀ p q : L.domain,
      riemannianEDistOf (I := 𝓡 (ψ (L.sub k)).dim) ((ψ (L.sub k)).metric w) (toC k p)
        (toC k q) ≤ riemannianEDistOf (L.pullback k (w - (xs (φ₀ (L.sub k))).time)) p q := by
    intro k w _ p q
    have h := riemannianEDistOf_domainMap_le L k (w - (xs (φ₀ (L.sub k))).time) p q
    have e : w - ((xs (φ₀ (L.sub k))).time : ℝ) + (c (L.sub k)).time = w := by
      rw [hct, sub_add_cancel]
    rw [e] at h
    exact (ChartFlow.riemannianEDistOf_uncast (hn (L.sub k)) (cf (L.sub k)) w
      (L.domainMap k p) (L.domainMap k q)).trans_le h
  have hroom' : ∀ k, ∀ w ∈ Ioo lo hi, ∀ p ∈ closure space,
      IsCompact (closure (riemannianBallOf ((ψ (L.sub k)).metric w) (toC k p) ρ₀)) ∧
      ∀ z, riemannianEDistOf (I := 𝓡 (ψ (L.sub k)).dim) ((ψ (L.sub k)).metric w) (toC k p) z <
          ENNReal.ofReal ρ₀ →
        ∃ q : L.domain, toC k q = z ∧
          riemannianEDistOf (L.pullback k (w - (xs (φ₀ (L.sub k))).time)) p q =
            riemannianEDistOf (I := 𝓡 (ψ (L.sub k)).dim) ((ψ (L.sub k)).metric w)
              (toC k p) z := by
    intro k w hw p hp
    have hroomk := hroomL k hw p hp
    refine ⟨(ChartFlow.isCompact_closure_riemannianBallOf_uncast (hn (L.sub k)) (cf (L.sub k))
      w ρ₀ (L.domainMap k p : (c (L.sub k)).Carrier)).2 ?_, ?_⟩
    · exact (hb (L.sub k)).isCompact_closure.of_isClosed_subset isClosed_closure
        (closure_mono ((riemannianBallOf_mono _ _ (by linarith)).trans
          (hroomk.trans inter_subset_right)))
    · refine (ChartFlow.forall_riemannianEDistOf_uncast_iff (hn (L.sub k)) (cf (L.sub k)) w ρ₀
        (L.domainMap k p : (c (L.sub k)).Carrier)
        (fun z e => ∃ q : L.domain, toC k q = z ∧
          riemannianEDistOf (L.pullback k (w - (xs (φ₀ (L.sub k))).time)) p q = e)).2
        fun z hz => ?_
      obtain ⟨q, hq, heq⟩ := ChartFlowLimit.riemannianEDistOf_pullback_eq L k hρ₀ p
        (hroomk.trans inter_subset_left) hz
      have e : w - (c (L.sub k)).time = w - ((xs (φ₀ (L.sub k))).time : ℝ) := by rw [hct]
      rw [e] at heq
      exact ⟨q, congrArg ((cf (L.sub k)).uncast (hn (L.sub k))) hq, heq⟩
  have hcurv : ∀ k, ∀ p ∈ closure space, ∀ w₁ ∈ Ioo lo hi, ∀ w₂ ∈ Ioo lo hi, w₁ ≤ w₂ →
      ∀ z ∈ Bamler.StdParabolic.parabolicNbhd (ψ (L.sub k)).metric (toC k p) w₂ ρ₀
        (-(w₂ - w₁)), curvDerivNorm 0 ((ψ (L.sub k)).metric z.1) z.2 ≤ (ρ₀ ^ 2)⁻¹ := by
    intro k p hp w₁ hw₁ w₂ hw₂ hle
    refine ChartFlow.curvDerivNorm_le_of_mem_parabolicNbhd_uncast (hn (L.sub k)) (cf (L.sub k))
      (L.domainMap k p : (c (L.sub k)).Carrier) fun σ hσ x hx => ?_
    rw [show w₂ + -(w₂ - w₁) = w₁ by ring, uIcc_of_ge hle] at hσ
    have hσ' : σ ∈ Icc ((c (L.sub k)).time - r ^ 2) ((c (L.sub k)).time + r ^ 2) :=
      ⟨(hIcc k (Ioo_subset_Icc_self hw₁)).1.trans hσ.1,
        hσ.2.trans (hIcc k (Ioo_subset_Icc_self hw₂)).2⟩
    have hxB := (hroomL k hw₂ p hp (riemannianBallOf_mono _ _ (by linarith) hx)).2
    exact ((hb (L.sub k)).curvature σ hσ' x hxB).trans
      (inv_anti₀ (pow_pos hρ₀ 2) (pow_le_pow_left₀ hρ₀.le hρ₀r 2))
  refine ⟨L, {
    idx := fun k => φ₀ (L.sub k)
    strictMono_idx := hφ₀.comp L.strictMono_sub
    converges := hconv
    E := E
    volume_E := hE
    timewise := htimewise
    lo := lo
    hi := hi
    time_mem := hT
    below_top := hbelow
    times_none := Ioo_subset_Icc_self.trans hnone
    times_some := fun k => Ioo_subset_Icc_self.trans (hwin k).1
    window := hwindow
    base_time := fun _ => rfl
    space := space
    isOpen_space := hso
    isCompact_closure_space := hsc
    center_mem_space := hcs
    chart := fun k => ψ (L.sub k)
    window_openTimes := hopen
    toCarrier := toC
    injective_toCarrier := fun k => (ChartFlow.injective_uncast _ _).comp
      (Subtype.val_injective.comp (L.injective_domainMap k))
    base := hbase
    dist_le := hdist
    ρ₀ := ρ₀
    ρ₀_pos := hρ₀
    room := hroom'
    curvature := hcurv }, fun k => hn (L.sub k), ?_⟩
  exact Realization.IsChartRealization.of_chartTriple_eq fun _ => rfl

/-- **The realization of Lemma 9.23 from chart data** (status P). In the setting of Section 9.4,
let points `x_i ∈ X^i` converge to `x_∞` within `𝔉` with `t(x_∞) < sup I^∞`, and let `ψ_k` be
regular charts of `X^{φ₀ k}` of dimension `n` through `x_{φ₀ k}` (chart point `y_k`) whose
chart flows satisfy the bounds of Definition 9.20 at scale `r` with volume `α`, and whose time
intervals are neighbourhoods of `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]`. Then the chart flows have a
local flow limit `L` (on their base balls, shifted by the base times `t(x_{φ₀ k})`) which is
realized in the flows (`Realization`): along a subsequence, on a shrunken window and neighbourhood,
with the maps of the limit domain into the charts `ψ` and uniform room `ρ₀`. The charts of the
realization are charts `ψ_k`, so they have dimension `n`. (A corollary of
`exists_chartRealization_of_chartFlows`, which also exports the chart data.) -/
theorem exists_realization_of_chartFlows (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) {n : ℕ} {r α : ℝ} (hr : 0 < r)
    (hα : 0 < α) {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀)
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (ht : ∀ k, ((xs (φ₀ k)).time : ℝ) ∈ (ψ k).times)
    (happ : ∀ k, (ψ k).toSpaceTime (yk k, ⟨_, ht k⟩) = xs (φ₀ k))
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2),
      ∃ D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs,
        ∀ k, (D.chart k).dim = n := by
  obtain ⟨L, D, hD, -⟩ := exists_chartRealization_of_chartFlows hS hconv hlt hr hα hφ₀ ψ hn yk ht
    happ hb hwk
  exact ⟨L, D, hD⟩

end Lemma923Map

/-! ### The realization from a witness -/

section Witness

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The realization of Lemma 9.23 from a witness and the chart window** (status P given the chart
data). In the setting of Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with
`t(x_∞) < sup I^∞`, and let `hwin` be chart data of a fixed dimension `n`: `r, α > 0`, a
subsequence `φ₀` and, for every `k`, a regular chart of `X^{φ₀ k}` of dimension `n` through
`x_{φ₀ k}` whose chart flow satisfies the bounds of Definition 9.20 and whose time interval is a
neighbourhood of `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]` (the conclusion of the chart-window lemma
`Witness.exists_chartFlows_window`, conditional on `UnscathedChartRealizationK`). Then the chart
flows `c` have a local flow limit `L`, shifted by base times `τ`, realized in the flows by a
realization `D` whose charts have dimension `n`. -/
theorem Witness.exists_realization_of_chartFlows_window (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) {n : ℕ}
    (hwin : ∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) :
    ∃ (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Lemma923Map.Realization P C J H L τ xInf w.point), ∀ k, (D.chart k).dim = n := by
  obtain ⟨r, α, hr, hα, φ₀, hφ₀, hk⟩ := hwin
  choose ψ hn yk ht happ hb hwk using hk
  obtain ⟨L, D, hD⟩ := Lemma923Map.exists_realization_of_chartFlows hS w.converges hlt hr hα
    hφ₀ ψ hn yk ht happ hb hwk
  exact ⟨r, hr, _, _, L, D, hD⟩

/-- **The realization of Lemma 9.23 from a witness, for the dimension of the chart data.** Given
chart data as produced by the chart-window lemma (`Witness.exists_chartFlows_window`, an existential
dimension `n`), the same chart data holds for some `n`, and there is a realization
whose charts have dimension `n`. -/
theorem Witness.exists_dim_realization_of_exists_chartFlows_window (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (hwin : ∃ (n : ℕ) (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) :
    ∃ n : ℕ, (∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) ∧
      (∃ (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
        (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
        (D : Lemma923Map.Realization P C J H L τ xInf w.point), ∀ k, (D.chart k).dim = n) := by
  obtain ⟨n, hn⟩ := hwin
  exact ⟨n, hn, w.exists_realization_of_chartFlows_window hS hlt hn⟩

/-- **The chart realization of Lemma 9.23 from a witness and the chart window** (status P given
the chart data). In the setting of Section 9.4, let the convergence be smooth at `x_∞` (witness
`w`) with `t(x_∞) < sup I^∞`, and let `hwin` be chart data of a fixed dimension `n` (as in
`Witness.exists_realization_of_chartFlows_window`). Then there are chart data `(r, α, φ₀, ψ, yk)`
of dimension `n` whose chart flows satisfy the bounds of Definition 9.20 and whose time intervals
are neighbourhoods of the chart windows, a local flow limit `L` of the chart flows, and a
realization `D` of `L` which is the chart realization of the chart data
(`Lemma923Map.Realization.IsChartRealization`). -/
theorem Witness.exists_chartRealization_of_chartFlows_window (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) {n : ℕ}
    (hwin : ∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) :
    ∃ (r α : ℝ) (hr : 0 < r), 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      ∃ (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
        (yk : ∀ k, (ψ k).Carrier),
        (∀ k, (((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k)).Bounds r α) ∧
        (∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
          (ψ k).openTimes) ∧
        ∃ (L : ChartFlowLimit
            (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
            hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
          (D : Lemma923Map.Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf
            w.point),
          D.IsChartRealization ψ hn yk := by
  obtain ⟨r, α, hr, hα, φ₀, hφ₀, hk⟩ := hwin
  choose ψ hn yk ht happ hb hwk using hk
  obtain ⟨L, D, -, hD⟩ := Lemma923Map.exists_chartRealization_of_chartFlows hS w.converges hlt hr
    hα hφ₀ ψ hn yk ht happ hb hwk
  exact ⟨r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hD⟩

/-- **The chart realization of Lemma 9.23 from a witness, for the dimension of the chart data.**
Given chart data as produced by the chart-window lemma (`Witness.exists_chartFlows_window`, an
existential dimension `n`), there are a dimension `n`, chart data of dimension `n` and a chart
realization of them (as in `Witness.exists_chartRealization_of_chartFlows_window`). -/
theorem Witness.exists_dim_chartRealization_of_exists_chartFlows_window (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (hwin : ∃ (n : ℕ) (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) :
    ∃ (n : ℕ) (r α : ℝ) (hr : 0 < r), 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      ∃ (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
        (yk : ∀ k, (ψ k).Carrier),
        (∀ k, (((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k)).Bounds r α) ∧
        (∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
          (ψ k).openTimes) ∧
        ∃ (L : ChartFlowLimit
            (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
            hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
          (D : Lemma923Map.Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf
            w.point),
          D.IsChartRealization ψ hn yk := by
  obtain ⟨n, hn⟩ := hwin
  exact ⟨n, w.exists_chartRealization_of_chartFlows_window hS hlt hn⟩

end Witness

end Bamler.MetricFlow.SmoothConvergence

end
