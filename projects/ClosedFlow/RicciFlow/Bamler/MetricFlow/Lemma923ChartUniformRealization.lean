/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformLimit

/-!
# UC1 and UC6: a chart realization of uniform shape

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 and Lemma 9.23 (`Lem_smooth_conv_local`). This file is UC1 and UC6 of the L7-W
plan (the project notes §1, checkpoint UC-B), towards the uniform chart clause
`UniformChartAt`. It proves no claim of the paper; it is infrastructure.

The realization of `exists_chartRealization_of_chartFlows` makes three choices that may depend on
the subsequence: the window `(lo, hi)` (through times `s₀ < t(x_∞) < s'` chosen inside
existentials), the neighbourhood `M'` (a ball of the terminal limit metric of a qualitative
radius) and the local flow limit itself (whose domain may be arbitrarily small, see
`LocalFlowLimitUniformBall`). Here every size is explicit and depends only on `n`, `r`, `s₀`,
`t(x_∞)` and `s'`.

## UC1: the constructor

- The window is that of `Setting.exists_window` for times `s₀ < T < s'` FIXED in advance
  (`Setting.exists_window_between`): it contains `[T - δ_w, T + δ_w]`,
  `δ_w = windowMargin s₀ T s' (r²/3) = min ((T - s₀)/2) ((s' - T)/2) (r²/12)`.
- The local flow limit is UC0's (`exists_chartFlowLimit_twoSided_all`), whose closed limit ball of
  radius `r/4` at the base time `0` (the time `t(x_∞)` of the realization) is compact.
- `M'` is the ball of radius `uniformSpaceRadius n r` of the limit metric at the base time; the
  room is `ρ₀ = uniformRoomRadius n r`, the value of `ChartFlowLimit.exists_room`. The room is
  obtained from distances at the base time instead of the terminal time
  (`ChartFlowLimit.riemannianBallOf_subset_of_pullback_zero_lt`).

## UC6: the time distortion of the limit flow

On the base balls `|Rm| ≤ r⁻²`, so the chart metrics at the times `σ` and `0` of the window of
the limit are uniformly equivalent with the factor `L = distortion n`
(`inner_ballSolution_le_of_abs_le`). The pulled-back metrics inherit this
(`ChartFlowLimit.inner_pullback_le`), and so does the limit flow, with the factor `3L`, through
`C⁰` convergence at one point (`ChartFlowLimit.inner_limit_le`). Hence:
- at every window time the closed limit ball of radius `ρ/(2√(3L))` about the centre is compact
  and lies in the limit ball of radius `ρ` at the base time
  (`ChartFlowLimit.isCompact_closedBall_limit_subset`);
- for all large `k`, at every window time, the pulled-back ball of radius `ρ/(4√L)` lies in that
  limit ball (`ChartFlowLimit.eventually_ball_pullback_subset_ball_limit_zero`), uniformly in the
  time.

## Main definitions

- `windowMargin s₀ T s' δ`: the margin `min ((T - s₀)/2) ((s' - T)/2) (δ/4)` of the window.
- `ChartFlow.uniformRoomRadius n r`, `ChartFlow.uniformSpaceRadius n r`,
  `ChartFlow.uniformLimitBallRadius n r`, `ChartFlow.uniformStageBallRadius n r`: the room `ρ₀`,
  the radius of `M'`, and the UC6 radii `ρu` and `ρb`; all positive.

## Main results

- `Setting.exists_window_between`: the window of the proof of Lemma 9.23 for given times
  `s₀ < T < s'`, with its ends explicit.
- `inner_ballSolution_le_of_abs_le`, `ChartFlow.Bounds.inner_ballSolution_le_of_abs_le`,
  `ChartFlowLimit.inner_pullback_le`, `ChartFlowLimit.inner_limit_le`: uniform equivalence of the
  metrics at the times `σ` and `0`, on the base balls, for the pulled-back metrics and for the
  limit flow.
- `Lemma923Map.eventually_riemannianEDistOf_pullback_lt_of_isCompact`: points of a limit ball with
  compact closed double are eventually close to the centre for the pulled-back metrics.
- `ChartFlowLimit.riemannianBallOf_subset_of_pullback_zero_lt`,
  `ChartFlowLimit.exists_room_uniform`: the room of the realization from closeness at the base
  time; the explicit `M'` and room.
- `ChartFlowLimit.isCompact_closedBall_limit_subset`,
  `ChartFlowLimit.eventually_ball_pullback_subset_ball_limit_zero`: **UC6** at the level of the
  local flow limit.
- `Lemma923Map.Realization.isCompact_closedBall_limitMetric_subset_space`,
  `Lemma923Map.Realization.eventually_mem_space_of_pullback_lt`: **UC6** for every realization of
  a local flow limit of chart flows whose `M'` contains the limit ball, at every time of its
  window (so also after shrinking and restricting).
- `Lemma923Map.exists_chartRealization_of_chartFlows_uniform`: **UC1**, the chart realization
  with explicit window, room and `M'`.
- `Lemma923Map.exists_chartRealization_of_chartFlows_uniformShape`: **UC1 and UC6**, the same
  with the bound on `4 (hi - lo)/ρ₀²`, `ρu ≤ ρ₀`, and the two UC6 clauses (the export for UC4).

## Labels

P: infrastructure, proved from the stated hypotheses. No C, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

/-! ### UC1: the window for fixed times `s₀ < T < s'` -/

/-- **The margin of the window** `min ((T - s₀)/2) ((s' - T)/2) (δ/4)`: the window of
`Setting.exists_window_between` contains `[T - margin, T + margin]`. -/
def windowMargin (s₀ T s' δ : ℝ) : ℝ :=
  min (min ((T - s₀) / 2) ((s' - T) / 2)) (δ / 4)

/-- The margin of the window is positive. -/
theorem windowMargin_pos {s₀ T s' δ : ℝ} (h₀ : s₀ < T) (h' : T < s') (hδ : 0 < δ) :
    0 < windowMargin s₀ T s' δ :=
  lt_min (lt_min (by linarith) (by linarith)) (by linarith)

section Window

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- **The window of the proof of Lemma 9.23 for fixed times `s₀ < T < s'`** (the explicit form of
`Setting.exists_window`): in the setting of Section 9.4, let `s₀ < T < s'` be times of `I^∞` and
let times `τ_i → T`. For `δ > 0` the window `(lo, hi)`,
`lo = max ((s₀ + T)/2) (T - δ/4)` and `hi = min ((T + s')/2) (T + δ/4)`, contains `T` and
`[T - windowMargin s₀ T s' δ, T + windowMargin s₀ T s' δ]`, has length at most `δ`, lies below a
time of `I^∞` and, with its closure, in the times of `X^∞`, and for large `i` in the times of
`X^i` and within `δ` of `τ_i`. -/
theorem Setting.exists_window_between (hS : Setting P C J H) {s₀ T s' : ℝ} (hs₀ : s₀ ∈ I none)
    (hs' : s' ∈ I none) (hs₀T : s₀ < T) (hTs' : T < s') {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lo hi : ℝ, T ∈ Ioo lo hi ∧ hi - lo ≤ δ ∧ (∃ s'' ∈ I none, hi < s'') ∧
      Icc lo hi ⊆ (P none).times ∧
      (∀ᶠ n in atTop, Icc lo hi ⊆ (P (some n)).times ∧ ∀ w ∈ Icc lo hi, |w - τ n| < δ) ∧
      lo = max ((s₀ + T) / 2) (T - δ / 4) ∧ hi = min ((T + s') / 2) (T + δ / 4) ∧
      lo ≤ T - windowMargin s₀ T s' δ ∧ T + windowMargin s₀ T s' δ ≤ hi := by
  have hlo₁ : (s₀ + T) / 2 ≤ max ((s₀ + T) / 2) (T - δ / 4) := le_max_left _ _
  have hlo₂ : T - δ / 4 ≤ max ((s₀ + T) / 2) (T - δ / 4) := le_max_right _ _
  have hlo₃ : max ((s₀ + T) / 2) (T - δ / 4) < T := max_lt (by linarith) (by linarith)
  have hhi₁ : min ((T + s') / 2) (T + δ / 4) ≤ (T + s') / 2 := min_le_left _ _
  have hhi₂ : min ((T + s') / 2) (T + δ / 4) ≤ T + δ / 4 := min_le_right _ _
  have hhi₃ : T < min ((T + s') / 2) (T + δ / 4) := lt_min (by linarith) (by linarith)
  have hm₁ : windowMargin s₀ T s' δ ≤ (T - s₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : windowMargin s₀ T s' δ ≤ (s' - T) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hm₃ : windowMargin s₀ T s' δ ≤ δ / 4 := min_le_right _ _
  have hIcc : Icc (max ((s₀ + T) / 2) (T - δ / 4)) (min ((T + s') / 2) (T + δ / 4)) ⊆
      I none := fun w hw =>
    (hS.ordConnected none).out hs₀ hs' ⟨by linarith [hw.1], by linarith [hw.2]⟩
  refine ⟨_, _, ⟨hlo₃, hhi₃⟩, by linarith, ⟨s', hs', by linarith⟩,
    hIcc.trans (hS.fullyDefined none), ?_, rfl, rfl, max_le (by linarith) (by linarith),
    le_min (by linarith) (by linarith)⟩
  filter_upwards [(hS.converges _ _ hIcc).2.1,
    hτ.eventually (Metric.ball_mem_nhds T (by positivity : 0 < δ / 4))] with n hn hτn
  refine ⟨hn.1.trans (hS.fullyDefined (some n)), fun w hw => ?_⟩
  rw [Real.dist_eq, abs_lt] at hτn
  obtain ⟨hτ₁, hτ₂⟩ := hτn
  rw [abs_lt]
  constructor <;> linarith [hw.1, hw.2]

end Window

/-! ### UC6: uniform equivalence of the metrics on the base balls -/

section StageDistortion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {t₀ : ℝ} {y : N} {r : ℝ}

/-- **Uniform equivalence of the metrics at the times `σ` and `0` on the base ball**, for
`|σ| ≤ r²/3`, with the factor `L = distortion (dim E)`: the flow restricted to the base ball
`B_{g(t₀)}(y, r)` and shifted in time satisfies `|Rm| ≤ r⁻²` everywhere on `[-r², r²]`
(`curvDerivNorm_ballSolution_le`), so `exp(-2n² r⁻² |σ|) g(0) ≤ g(σ) ≤ exp(2n² r⁻² |σ|) g(0)`
(DifferentialGeometry `metric_inner_exp_bounds_of_curvature_bound`). The case `σ = r²/3` is
`inner_ballSolution_le`. -/
theorem inner_ballSolution_le_of_abs_le (hr : 0 < r)
    (hg : IsRicciFlowOn g (Icc (t₀ - r ^ 2) (t₀ + r ^ 2)))
    (hRm : ∀ s ∈ Icc (t₀ - r ^ 2) (t₀ + r ^ 2), ∀ z ∈ riemannianBallOf (g t₀) y r,
      curvDerivNorm 0 (g s) z ≤ (r ^ 2)⁻¹)
    {σ : ℝ} (hσ : |σ| ≤ r ^ 2 / 3) (x : baseBall g t₀ y r) (v : TangentSpace 𝓘(ℝ, E) x) :
    ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric σ).inner x v v ≤
        distortion (Module.finrank ℝ E) *
          ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0).inner x v v ∧
      ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric 0).inner x v v ≤
        distortion (Module.finrank ℝ E) *
          ((ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2)).base.metric σ).inner x v v := by
  set S := ballSolution g t₀ y r (r ^ 2) (pow_pos hr 2) with hSdef
  have hS : IsSolutionOn S := isSolutionOn_ballSolution (pow_pos hr 2) hg
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hsq : ∀ u ∈ Icc (-(r ^ 2)) (r ^ 2),
      Tensor0SBundle.normSq0S (S.base.metric u) x 4 (S.base.rm04 u x) ≤ ((r ^ 2)⁻¹) ^ 2 := by
    intro u hu
    have h := curvDerivNorm_ballSolution_le hr hRm hu x
    rw [curvDerivNorm_zero_eq_sqrt] at h
    change Tensor0SBundle.normSq0S (S.base.metric u) x 4 (metricRm04 (S.base.metric u) x) ≤ _
    rw [metricRm04_apply]
    by_cases h0 :
        0 ≤ Tensor0SBundle.normSq0S (S.base.metric u) x 4 (metricRm04At (S.base.metric u) x)
    · rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    · exact (lt_of_not_ge h0).le.trans (sq_nonneg _)
  have hexp : ∀ a : ℝ, |a| = |σ| →
      Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (((r ^ 2)⁻¹) ^ 2) * |a|) ≤
        distortion (Module.finrank ℝ E) := by
    intro a ha
    rw [ha, Real.sqrt_sq (by positivity), distortion]
    apply Real.exp_le_exp.2
    have h3 : (r ^ 2)⁻¹ * |σ| ≤ 1 / 3 := by
      rw [inv_mul_le_iff₀ hr2]
      linarith
    have hn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
    calc 2 * (Module.finrank ℝ E : ℝ) ^ 2 * (r ^ 2)⁻¹ * |σ|
        = 2 * (Module.finrank ℝ E : ℝ) ^ 2 * ((r ^ 2)⁻¹ * |σ|) := by ring
      _ ≤ 2 * (Module.finrank ℝ E : ℝ) ^ 2 * (1 / 3) := by gcongr
      _ = 2 * (Module.finrank ℝ E : ℝ) ^ 2 / 3 := by ring
  have hmem0 : (0 : ℝ) ∈ Icc (-(r ^ 2)) (r ^ 2) := ⟨by linarith, by linarith⟩
  have hmemσ : σ ∈ Icc (-(r ^ 2)) (r ^ 2) := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hσ
    exact ⟨by linarith, by linarith⟩
  have h1 := (metric_inner_exp_bounds_of_curvature_bound S hS subset_rfl subset_rfl x hsq hmemσ
    hmem0 v).2
  have h2 := (metric_inner_exp_bounds_of_curvature_bound S hS subset_rfl subset_rfl x hsq hmem0
    hmemσ v).2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (hexp _ (by rw [sub_zero]))
      (metric_inner_self_nonneg _ x v)),
    h2.trans (mul_le_mul_of_nonneg_right (hexp _ (by rw [zero_sub, abs_neg]))
      (metric_inner_self_nonneg _ x v))⟩

/-- **Uniform equivalence of the metrics at the times `σ` and `0` on the base ball of a chart
flow** with the bounds of Definition 9.20, for `|σ| ≤ r²/3`, with the factor `L = distortion n`
(`inner_ballSolution_le_of_abs_le` in the model space `ℝⁿ`). -/
theorem ChartFlow.Bounds.inner_ballSolution_le_of_abs_le {n : ℕ} {c : ChartFlow.{u} n}
    {r α : ℝ} (hb : c.Bounds r α) (hr : 0 < r) {σ : ℝ} (hσ : |σ| ≤ r ^ 2 / 3)
    (x : baseBall c.metric c.time c.point r)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric σ).inner x v v ≤
        distortion n *
          ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0).inner
            x v v ∧
      ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0).inner x v v ≤
        distortion n *
          ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric σ).inner
            x v v := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h := Bamler.MetricFlow.SmoothConvergence.inner_ballSolution_le_of_abs_le hr
    hb.isRicciFlowOn hb.curvature hσ x v
  rw [hfin] at h
  exact h

end StageDistortion

/-! ### UC6: passing pointwise comparisons and closeness to the limit -/

namespace Lemma923Map

section Limit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t}

/-- The pulled-back metrics at a time `σ` of the window converge to the limit metric at `σ` on
compact subsets of the domain (the field `tendsto` at one time). -/
theorem metricCInfConvergenceOnCompacts_pullback (L : LocalFlowLimit g y hst r R) {σ : ℝ}
    (hσ : σ ∈ Icc ((s + t) / 2) t) :
    MetricCInfConvergenceOnCompacts (fun k => L.pullback k σ) (L.limit σ)
      (L.metric.restrictOpen L.domain) := by
  intro K hK m ε hε
  obtain ⟨N, hN⟩ := L.tendsto K hK m ε hε
  exact ⟨N, fun k hk => hN k hk σ hσ⟩

/-- **A pointwise comparison of the pulled-back metrics passes to the limit flow**, with the
factor `3`: if `g_k(σ) ≤ Λ g_k(σ')` for every `k` (as quadratic forms), then
`g_∞(σ) ≤ 3Λ g_∞(σ')`. (At one point, eventually `g_∞ ≤ 2 g_k` at `σ` and `g_k ≤ (3/2) g_∞` at
`σ'`, by `C⁰` convergence.) -/
theorem inner_limit_le_of_inner_pullback_le (L : LocalFlowLimit g y hst r R) {σ σ' : ℝ}
    (hσ : σ ∈ Icc ((s + t) / 2) t) (hσ' : σ' ∈ Icc ((s + t) / 2) t) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ k (x : L.domain) (v : TangentSpace 𝓘(ℝ, E) x),
      (L.pullback k σ).inner x v v ≤ Λ * (L.pullback k σ').inner x v v)
    (x : L.domain) (v : TangentSpace 𝓘(ℝ, E) x) :
    (L.limit σ).inner x v v ≤ 3 * Λ * (L.limit σ').inner x v v := by
  obtain ⟨k, hk, hk'⟩ :=
    (((metricCInfConvergenceOnCompacts_pullback L hσ).eventually_quadratic_bounds
      isCompact_singleton (ε := 1 / 2) (by norm_num)).and
    ((metricCInfConvergenceOnCompacts_pullback L hσ').eventually_quadratic_bounds
      isCompact_singleton (ε := 1 / 2) (by norm_num))).exists
  have h1 := (hk x (mem_singleton x) v).1
  have h2 := (hk' x (mem_singleton x) v).2
  have h3 := mul_le_mul_of_nonneg_left h2 hΛ
  have h4 := h k x v
  nlinarith

/-- **Points of a limit ball are eventually close to the centre for the pulled-back metrics.** Let
`σ` be a time of the window and let the closed ball `B̄_{g_∞(σ)}(c, ρ)` be compact. For
`0 < δ ≤ ρ/2`, for all large `k`, every point of `B̄_{g_∞(σ)}(c, δ)` is within `4δ` of the centre
`c` for `g_k(σ)`. (Eventually `g_k(σ) ≤ 4 g_∞(σ)` on the compact ball; a first-exit comparison in
the open ball of radius `ρ` doubles distances at most.) The case `σ = t` is the core of
`exists_space_riemannianEDistOf_pullback_lt`. -/
theorem eventually_riemannianEDistOf_pullback_lt_of_isCompact (L : LocalFlowLimit g y hst r R)
    {σ : ℝ} (hσ : σ ∈ Icc ((s + t) / 2) t) {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : 2 * δ ≤ ρ)
    (hK : IsCompact (riemannianClosedBallOf (L.limit σ) (⟨L.center, L.center_mem⟩ : L.domain) ρ)) :
    ∀ᶠ k in atTop, ∀ p ∈ riemannianClosedBallOf (L.limit σ)
        (⟨L.center, L.center_mem⟩ : L.domain) δ,
      riemannianEDistOf (L.pullback k σ) ⟨L.center, L.center_mem⟩ p < ENNReal.ofReal (4 * δ) := by
  set O : L.domain := ⟨L.center, L.center_mem⟩ with hO
  set h₀ := L.limit σ with hh₀
  filter_upwards [(metricCInfConvergenceOnCompacts_pullback L hσ).eventually_quadratic_bounds hK
    (ε := 3) (by norm_num)] with k hk p hp
  let U : TopologicalSpace.Opens L.domain :=
    ⟨riemannianBallOf h₀ O ρ, isOpen_riemannianBallOf _ _ _⟩
  have hp' : riemannianEDistOf h₀ O p ≤ ENNReal.ofReal δ := hp
  have hlt2 : riemannianEDistOf h₀ O p < ENNReal.ofReal (2 * δ) :=
    hp'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hpU : p ∈ U := hlt2.trans_le (ENNReal.ofReal_le_ofReal hδρ)
  have hOU : O ∈ U := by
    change riemannianEDistOf h₀ O O < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : RegularSpace U := inferInstance
  have hcmp : ∀ (z : U) (v : TangentSpace 𝓘(ℝ, E) z),
      (1 / 2 : ℝ) ^ 2 * ((L.pullback k σ).restrictOpen U).inner z v v ≤
        (h₀.restrictOpen U).inner z v v := by
    intro z v
    have hzK : (z : L.domain) ∈ riemannianClosedBallOf h₀ O ρ :=
      show riemannianEDistOf h₀ O z ≤ ENNReal.ofReal ρ from
        le_of_lt (show riemannianEDistOf h₀ O z < ENNReal.ofReal ρ from z.2)
    have hb := (hk z hzK v).2
    change (1 / 2 : ℝ) ^ 2 * (L.pullback k σ).inner z v v ≤ h₀.inner z v v
    nlinarith
  have hrestr : riemannianEDistOf (h₀.restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩ <
      ENNReal.ofReal (2 * δ) :=
    Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset h₀ U
      ⟨O, hOU⟩ ⟨p, hpU⟩ (riemannianBallOf_mono _ _ hδρ) hlt2
  have hcomp := Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
    ((L.pullback k σ).restrictOpen U) (h₀.restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩ (c := 1 / 2)
    (R := 4 * δ) (by norm_num) (fun z _ v => hcmp z v)
    (by rw [show (1 / 2 : ℝ) * (4 * δ) = 2 * δ by ring]; exact hrestr)
  have hreal : (riemannianEDistOf (h₀.restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩).toReal < 2 * δ :=
    ENNReal.toReal_lt_of_lt_ofReal hrestr
  calc riemannianEDistOf (L.pullback k σ) O p
      ≤ riemannianEDistOf ((L.pullback k σ).restrictOpen U) ⟨O, hOU⟩ ⟨p, hpU⟩ :=
        riemannianEDistOf_le_restrictOpen _ U ⟨O, hOU⟩ ⟨p, hpU⟩
    _ ≤ _ := hcomp
    _ < ENNReal.ofReal (4 * δ) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith), div_lt_iff₀ (by norm_num)]
        linarith

end Limit

end Lemma923Map

/-! ### UC1 and UC6 for local flow limits of chart flows -/

namespace ChartFlow

variable {n : ℕ}

/-- **The uniform room** `min r (captureRadius n r (r₂/8) / 6)`, `r₂ = terminalRadius n r`: the
room `ρ₀` of the realization of `exists_chartRealization_of_chartFlows_uniform` (the value of
`ChartFlowLimit.exists_room` for the capture radius `r₂/8` of UC0). -/
def uniformRoomRadius (n : ℕ) (r : ℝ) : ℝ :=
  min r (captureRadius n r (terminalRadius n r / 8) / 6)

/-- **The uniform radius of `M'`** `min (captureRadius n r (r₂/8) / (16 Λ)) (r/8)`,
`Λ = distortionFactor n`: `M'` is the limit ball of this radius about the centre at the base
time. -/
def uniformSpaceRadius (n : ℕ) (r : ℝ) : ℝ :=
  min (captureRadius n r (terminalRadius n r / 8) / (16 * distortionFactor n)) (r / 8)

/-- **The uniform limit-ball radius** `uniformSpaceRadius n r / (2 √(3L))`, `L = distortion n`:
at every window time the closed limit ball of this radius is compact and lies in `M'`
(`ρu` of `UniformShape`). -/
def uniformLimitBallRadius (n : ℕ) (r : ℝ) : ℝ :=
  uniformSpaceRadius n r / (2 * Real.sqrt (3 * distortion n))

/-- **The uniform stage-ball radius** `uniformSpaceRadius n r / (4 √L)`, `L = distortion n`: for
all large `k`, at every window time, the pulled-back ball of this radius lies in `M'` (`ρb` of
UC3). -/
def uniformStageBallRadius (n : ℕ) (r : ℝ) : ℝ :=
  uniformSpaceRadius n r / (4 * Real.sqrt (distortion n))

/-- The uniform room is positive. -/
theorem uniformRoomRadius_pos {r : ℝ} (hr : 0 < r) : 0 < uniformRoomRadius n r :=
  lt_min hr (div_pos (captureRadius_pos n hr (by have := terminalRadius_pos n hr; positivity))
    (by norm_num))

/-- The uniform radius of `M'` is positive. -/
theorem uniformSpaceRadius_pos {r : ℝ} (hr : 0 < r) : 0 < uniformSpaceRadius n r :=
  lt_min (div_pos (captureRadius_pos n hr (by have := terminalRadius_pos n hr; positivity))
    (by have := distortionFactor_pos n; positivity)) (by linarith)

/-- The uniform limit-ball radius is positive. -/
theorem uniformLimitBallRadius_pos {r : ℝ} (hr : 0 < r) : 0 < uniformLimitBallRadius n r :=
  div_pos (uniformSpaceRadius_pos hr)
    (by have := one_le_distortion n; positivity)

/-- The uniform stage-ball radius is positive. -/
theorem uniformStageBallRadius_pos {r : ℝ} (hr : 0 < r) : 0 < uniformStageBallRadius n r :=
  div_pos (uniformSpaceRadius_pos hr)
    (by have := one_le_distortion n; positivity)

/-- `uniformSpaceRadius n r ≤ r/8`. -/
theorem uniformSpaceRadius_le (n : ℕ) (r : ℝ) : uniformSpaceRadius n r ≤ r / 8 :=
  min_le_right _ _

/-- **Four times the radius of `M'` is below the closeness radius of the room**
`captureRadius n r (r₂/8) / 2 / Λ`. -/
theorem four_mul_uniformSpaceRadius_lt {r : ℝ} (hr : 0 < r) :
    4 * uniformSpaceRadius n r <
      captureRadius n r (terminalRadius n r / 8) / 2 / distortionFactor n := by
  have hΛ := distortionFactor_pos n
  have hcap := captureRadius_pos n hr (by have := terminalRadius_pos n hr; positivity :
    0 < terminalRadius n r / 8)
  have h1 : uniformSpaceRadius n r ≤
      captureRadius n r (terminalRadius n r / 8) / (16 * distortionFactor n) := min_le_left _ _
  have h2 : captureRadius n r (terminalRadius n r / 8) / 2 / distortionFactor n =
      2 * (4 * (captureRadius n r (terminalRadius n r / 8) / (16 * distortionFactor n))) := by
    have := hΛ.ne'
    field_simp
    ring
  have h3 : 0 < captureRadius n r (terminalRadius n r / 8) / (16 * distortionFactor n) := by
    positivity
  linarith

/-- **The uniform limit-ball radius is at most the uniform room** (`ρu ≤ ρ₀` of
`UniformShape`). -/
theorem uniformLimitBallRadius_le_uniformRoomRadius {r : ℝ} (hr : 0 < r) :
    uniformLimitBallRadius n r ≤ uniformRoomRadius n r := by
  have hΛ := one_le_distortionFactor n
  have hcap := captureRadius_pos n hr (by have := terminalRadius_pos n hr; positivity :
    0 < terminalRadius n r / 8)
  have hsp := uniformSpaceRadius_pos (n := n) hr
  have hs : 1 ≤ 2 * Real.sqrt (3 * distortion n) := by
    have : 1 ≤ Real.sqrt (3 * distortion n) :=
      Real.one_le_sqrt.2 (by linarith [one_le_distortion n])
    linarith
  have h1 : uniformLimitBallRadius n r ≤ uniformSpaceRadius n r := div_le_self hsp.le hs
  have h2 : uniformSpaceRadius n r ≤
      captureRadius n r (terminalRadius n r / 8) / (16 * distortionFactor n) := min_le_left _ _
  have h3 : captureRadius n r (terminalRadius n r / 8) / (16 * distortionFactor n) ≤
      captureRadius n r (terminalRadius n r / 8) / 6 :=
    div_le_div_of_nonneg_left hcap.le (by norm_num) (by linarith)
  exact le_min (by linarith [uniformSpaceRadius_le n r]) (by linarith)

end ChartFlow

namespace ChartFlowLimit

open ChartFlow

variable {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}

/-- The base time `0` lies in the window `[-r²/3, r²/3]` of a local flow limit of chart flows. -/
theorem zero_mem_window (hr0 : 0 < r) :
    (0 : ℝ) ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) :=
  ⟨by nlinarith [pow_pos hr0 2], by positivity⟩

/-- **Uniform equivalence of the pulled-back metrics at the times `σ` and `0`**, for `σ` in the
window `[-r²/3, r²/3]` of a local flow limit of chart flows with the bounds of Definition 9.20, with
the factor `L = distortion n` (`inner_ballSolution_le_of_abs_le` at the image point). -/
theorem inner_pullback_le (hb : ∀ i, (c i).Bounds r α) (L : ChartFlowLimit c hr r₁ R₁) (k : ℕ)
    {σ : ℝ} (hσ : σ ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3)) (x : L.domain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (L.pullback k σ).inner x v v ≤ distortion n * (L.pullback k 0).inner x v v ∧
      (L.pullback k 0).inner x v v ≤ distortion n * (L.pullback k σ).inner x v v := by
  have hσ' : |σ| ≤ r ^ 2 / 3 := abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩
  rw [L.pullback_inner_domainMap k σ x v v, L.pullback_inner_domainMap k 0 x v v]
  exact (hb (L.sub k)).inner_ballSolution_le_of_abs_le hr hσ' (L.domainMap k x) _

/-- **Uniform equivalence of the limit metrics at the times `σ` and `0`**, for `σ` in the window,
with the factor `3L`, `L = distortion n` (`inner_pullback_le` passed to the limit). -/
theorem inner_limit_le (hb : ∀ i, (c i).Bounds r α) (L : ChartFlowLimit c hr r₁ R₁) {σ : ℝ}
    (hσ : σ ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3)) (x : L.domain)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    (L.limit σ).inner x v v ≤ 3 * distortion n * (L.limit 0).inner x v v ∧
      (L.limit 0).inner x v v ≤ 3 * distortion n * (L.limit σ).inner x v v := by
  have hΛ : 0 ≤ distortion n := by linarith [one_le_distortion n]
  exact ⟨Lemma923Map.inner_limit_le_of_inner_pullback_le L hσ (zero_mem_window hr) hΛ
      (fun k x v => (inner_pullback_le hb L k hσ x v).1) x v,
    Lemma923Map.inner_limit_le_of_inner_pullback_le L (zero_mem_window hr) hσ hΛ
      (fun k x v => (inner_pullback_le hb L k hσ x v).2) x v⟩

/-- **Distances of the pulled-back metric at the base time are at most `√L` times those at a time
`σ` of the window**, `L = distortion n`. -/
theorem riemannianEDistOf_pullback_zero_le (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr r₁ R₁) (k : ℕ) {σ : ℝ}
    (hσ : σ ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3)) (p q : L.domain) :
    riemannianEDistOf (L.pullback k 0) p q ≤
      ENNReal.ofReal (Real.sqrt (distortion n)) * riemannianEDistOf (L.pullback k σ) p q :=
  edistOf_le_of_quad _ _ (by linarith [one_le_distortion n])
    (fun x v => (inner_pullback_le hb L k hσ x v).2) p q

/-- **Distances of the limit metric at the base time are at most `√(3L)` times those at a time
`σ` of the window**, `L = distortion n`. -/
theorem riemannianEDistOf_limit_zero_le (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr r₁ R₁) {σ : ℝ}
    (hσ : σ ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3)) (p q : L.domain) :
    riemannianEDistOf (L.limit 0) p q ≤
      ENNReal.ofReal (Real.sqrt (3 * distortion n)) * riemannianEDistOf (L.limit σ) p q :=
  edistOf_le_of_quad _ _ (by linarith [one_le_distortion n])
    (fun x v => (inner_limit_le hb L hσ x v).2) p q

/-- **UC6, limit form.** For a local flow limit of chart flows with the bounds of Definition 9.20,
let the closed limit ball of radius `ρK` about the centre at the base time be compact, and let
`0 < ρ ≤ 2ρK`. At every time `σ` of the window, the closed limit ball of radius `ρ/(2√(3L))`
about the centre is compact and lies in the limit ball of radius `ρ` at the base time
(`L = distortion n`). -/
theorem isCompact_closedBall_limit_subset (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr r₁ R₁) {σ : ℝ}
    (hσ : σ ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3)) {ρ ρK : ℝ} (hρ : 0 < ρ)
    (hρK : ρ / 2 ≤ ρK)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      ρK)) :
    IsCompact (riemannianClosedBallOf (L.limit σ) (⟨L.center, L.center_mem⟩ : L.domain)
        (ρ / (2 * Real.sqrt (3 * distortion n)))) ∧
      riemannianClosedBallOf (L.limit σ) (⟨L.center, L.center_mem⟩ : L.domain)
          (ρ / (2 * Real.sqrt (3 * distortion n))) ⊆
        riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ ρ := by
  have hs : 0 < Real.sqrt (3 * distortion n) :=
    Real.sqrt_pos.2 (by linarith [one_le_distortion n])
  have hsub : riemannianClosedBallOf (L.limit σ) (⟨L.center, L.center_mem⟩ : L.domain)
      (ρ / (2 * Real.sqrt (3 * distortion n))) ⊆
        riemannianClosedBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (ρ / 2) := by
    intro z hz
    change riemannianEDistOf (L.limit 0) ⟨L.center, L.center_mem⟩ z ≤ ENNReal.ofReal (ρ / 2)
    calc _ ≤ ENNReal.ofReal (Real.sqrt (3 * distortion n)) *
          riemannianEDistOf (L.limit σ) ⟨L.center, L.center_mem⟩ z :=
          riemannianEDistOf_limit_zero_le hb L hσ _ z
      _ ≤ ENNReal.ofReal (Real.sqrt (3 * distortion n)) *
          ENNReal.ofReal (ρ / (2 * Real.sqrt (3 * distortion n))) := by
          gcongr
          exact hz
      _ = ENNReal.ofReal (ρ / 2) := by
          rw [← ENNReal.ofReal_mul hs.le]
          congr 1
          have := hs.ne'
          field_simp
  refine ⟨hK.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
    (hsub.trans (riemannianClosedBallOf_mono _ _ hρK)), hsub.trans fun z hz => ?_⟩
  exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith))

/-- **UC6, stage form.** For a local flow limit of chart flows with the bounds of Definition 9.20,
let the closed limit ball of radius `ρK` about the centre at the base time be compact, and let
`0 < ρ ≤ ρK`. For all large `k`, at EVERY time `σ` of the window, the pulled-back ball of radius
`ρ/(4√L)` about the centre lies in the limit ball of radius `ρ` at the base time
(`L = distortion n`): it lies in the pulled-back ball of radius `ρ/4` at the base time
(`riemannianEDistOf_pullback_zero_le`), which eventually lies in the limit ball
(`LocalFlowLimit.eventually_ball_pullback_subset`). -/
theorem eventually_ball_pullback_subset_ball_limit_zero (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr r₁ R₁) {ρ ρK : ℝ} (hρ : 0 < ρ) (hρK : ρ ≤ ρK)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      ρK)) :
    ∀ᶠ k in atTop, ∀ σ ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3),
      riemannianBallOf (L.pullback k σ) (⟨L.center, L.center_mem⟩ : L.domain)
          (ρ / (4 * Real.sqrt (distortion n))) ⊆
        riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ ρ := by
  have hs : 0 < Real.sqrt (distortion n) := Real.sqrt_pos.2 (by linarith [one_le_distortion n])
  have hK' : IsCompact (closure (riemannianBallOf (L.limit 0)
      (⟨L.center, L.center_mem⟩ : L.domain) ρ)) :=
    hK.of_isClosed_subset isClosed_closure ((closure_minimal
      (fun z (hz : riemannianEDistOf _ _ z < _) => (le_of_lt hz : riemannianEDistOf _ _ z ≤ _))
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)).trans
      (riemannianClosedBallOf_mono _ _ hρK))
  filter_upwards [L.eventually_ball_pullback_subset (zero_mem_window hr) hρ hK'] with k hk σ hσ
    z hz
  refine hk ?_
  change riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ z < ENNReal.ofReal (ρ / 4)
  calc _ ≤ ENNReal.ofReal (Real.sqrt (distortion n)) *
        riemannianEDistOf (L.pullback k σ) ⟨L.center, L.center_mem⟩ z :=
        riemannianEDistOf_pullback_zero_le hb L k hσ _ z
    _ < ENNReal.ofReal (Real.sqrt (distortion n)) *
        ENNReal.ofReal (ρ / (4 * Real.sqrt (distortion n))) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top hz
    _ = ENNReal.ofReal (ρ / 4) := by
        rw [← ENNReal.ofReal_mul hs.le]
        congr 1
        have := hs.ne'
        field_simp

/-- **The room of the realization from closeness at the base time** (the base-time form of
`ChartFlowLimit.exists_room`). Let `p` be a point of the limit domain within
`captureRadius n r r₁ / 2 / Λ` of the centre for the pulled-back metric at the base time
(`Λ = distortionFactor n`). Then, at every time `w` of the window `[t_k - r², t_k + r²]` of the
`k`-th chart, the chart ball of radius `3ρ₀`, `ρ₀ = min r (captureRadius n r r₁ / 6)`, about the
image of `p` lies in the image of the limit domain and in the base ball. -/
theorem riemannianBallOf_subset_of_pullback_zero_lt (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr r₁ R₁) (hr₁ : 0 < r₁) (k : ℕ) {w : ℝ}
    (hw : w ∈ Icc ((c (L.sub k)).time - r ^ 2) ((c (L.sub k)).time + r ^ 2)) {p : L.domain}
    (hp : riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ p <
      ENNReal.ofReal (captureRadius n r r₁ / 2 / distortionFactor n)) :
    riemannianBallOf ((c (L.sub k)).metric w) (L.domainMap k p)
        (3 * min r (captureRadius n r r₁ / 6)) ⊆
      range (fun q => (L.domainMap k q : (c (L.sub k)).Carrier)) ∩
        riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point r := by
  have hΛ0 : 0 < distortionFactor n := distortionFactor_pos n
  have hΛ1 : 1 ≤ distortionFactor n := one_le_distortionFactor n
  have hε0 : 0 < captureRadius n r r₁ := captureRadius_pos n hr hr₁
  have hA0 : 0 ≤ min r₁ (r / (3 * distortionFactor n)) := (lt_min hr₁ (by positivity)).le
  have hεr : captureRadius n r r₁ ≤ r / distortionFactor n :=
    (div_le_self hA0 hΛ1).trans (min_le_div_distortionFactor r r₁ hr)
  -- the image of `p` is close to the base point at the base time
  have h1 : (L.domainMap k p : (c (L.sub k)).Carrier) ∈ riemannianBallOf
      ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point
      (captureRadius n r r₁ / 2 / distortionFactor n) := by
    have h := Lemma923Map.riemannianEDistOf_domainMap_le L k 0 ⟨L.center, L.center_mem⟩ p
    rw [Lemma923Map.domainMap_center, zero_add] at h
    exact h.trans_lt hp
  -- and so at the time `w`
  have hρ : riemannianBallOf ((c (L.sub k)).metric w) (c (L.sub k)).point
      (captureRadius n r r₁ / 2) ⊆
        riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point r :=
    (riemannianBallOf_mono _ _ ((half_le_self hε0.le).trans hεr)).trans
      ((hb (L.sub k)).riemannianBallOf_window_subset hr hw)
  have h2 : riemannianEDistOf ((c (L.sub k)).metric w) (c (L.sub k)).point (L.domainMap k p) <
      ENNReal.ofReal (captureRadius n r r₁ / 2) :=
    (hb (L.sub k)).riemannianBallOf_subset hr hw ((c (L.sub k)).time_mem_Icc r)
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

/-- **The uniform room** (the explicit form of `ChartFlowLimit.exists_room`). Let `L` be a local
flow limit of chart flows with the bounds of Definition 9.20 and capture radius `r₂/8`
(`r₂ = terminalRadius n r`), whose closed limit ball of radius `r/4` about the centre at the base
time is compact. Then `M'`, the limit ball of radius `uniformSpaceRadius n r` about the centre at
the base time, has compact closure and contains the centre, and there is `N` such that, for
`k ≥ N`, at every time `w` of the window `[t_k - r², t_k + r²]` and about the image of every point
of the closure of `M'`, the chart ball of radius `3ρ₀`, `ρ₀ = uniformRoomRadius n r`, lies in the
image of the limit domain and in the base ball. -/
theorem exists_room_uniform (hb : ∀ i, (c i).Bounds r α)
    (L : ChartFlowLimit c hr (terminalRadius n r / 8) R₁)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (r / 4))) :
    IsCompact (closure (riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
        (uniformSpaceRadius n r))) ∧
      (⟨L.center, L.center_mem⟩ : L.domain) ∈
        riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (uniformSpaceRadius n r) ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Icc ((c (L.sub k)).time - r ^ 2) ((c (L.sub k)).time + r ^ 2),
        ∀ p ∈ closure (riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (uniformSpaceRadius n r)),
          riemannianBallOf ((c (L.sub k)).metric w) (L.domainMap k p)
              (3 * uniformRoomRadius n r) ⊆
            range (fun q => (L.domainMap k q : (c (L.sub k)).Carrier)) ∩
              riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time) (c (L.sub k)).point r := by
  have hρM := uniformSpaceRadius_pos (n := n) hr
  have hρM8 := uniformSpaceRadius_le n r
  have hr₁ : 0 < terminalRadius n r / 8 := by have := terminalRadius_pos n hr; positivity
  have hcap : 0 < captureRadius n r (terminalRadius n r / 8) / 2 / distortionFactor n := by
    have := distortionFactor_pos n
    have := captureRadius_pos n hr hr₁
    positivity
  have hcl : closure (riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r)) ⊆ riemannianClosedBallOf (L.limit 0) ⟨L.center, L.center_mem⟩
        (uniformSpaceRadius n r) :=
    closure_minimal
      (fun z (hz : riemannianEDistOf _ _ z < _) => (le_of_lt hz : riemannianEDistOf _ _ z ≤ _))
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  refine ⟨hK.of_isClosed_subset isClosed_closure
    (hcl.trans (riemannianClosedBallOf_mono _ _ (by linarith))), ?_, ?_⟩
  · change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρM
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Lemma923Map.eventually_riemannianEDistOf_pullback_lt_of_isCompact L (zero_mem_window hr)
      hρM (by linarith) hK)
  exact ⟨N, fun k hk w hw p hp => riemannianBallOf_subset_of_pullback_zero_lt hb L hr₁ k hw
    ((hN k hk p (hcl hp)).trans ((ENNReal.ofReal_lt_ofReal_iff hcap).2
      (four_mul_uniformSpaceRadius_lt hr)))⟩

end ChartFlowLimit

/-! ### UC6 for realizations -/

namespace Lemma923Map.Realization

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}
  {L : ChartFlowLimit c hr r₁ R₁} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **UC6 for a realization, limit form** (`ρu` of `UniformShape`). Let `D` be a realization of a
local flow limit `L` of chart flows with the bounds of Definition 9.20, let the closed limit ball
of radius `ρK` about the centre at the base time be compact, and let `M'` contain the limit ball
of radius `ρ ≤ 2ρK` at the base time. At every time `w` of the window, the closed ball of the limit
metric `g'_w` of radius `ρ/(2√(3L))` about the centre is compact and lies in `M'`
(`L = distortion n`). -/
theorem isCompact_closedBall_limitMetric_subset_space (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α) {ρ ρK : ℝ} (hρ : 0 < ρ) (hρK : ρ / 2 ≤ ρK)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      ρK))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain) ρ ⊆ D.space)
    {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    IsCompact (riemannianClosedBallOf (D.limitMetric w) (⟨L.center, L.center_mem⟩ : L.domain)
        (ρ / (2 * Real.sqrt (3 * distortion n)))) ∧
      riemannianClosedBallOf (D.limitMetric w) (⟨L.center, L.center_mem⟩ : L.domain)
        (ρ / (2 * Real.sqrt (3 * distortion n))) ⊆ D.space := by
  obtain ⟨h1, h2⟩ := ChartFlowLimit.isCompact_closedBall_limit_subset hb L (D.sub_time_mem_Icc hw)
    hρ hρK hK
  exact ⟨h1, h2.trans hsp⟩

/-- **UC6 for a realization, stage form** (`ρb` of UC3). Under the hypotheses of
`isCompact_closedBall_limitMetric_subset_space` with `ρ ≤ ρK`, for all large `k`, at every time
`w` of the window, every point within `ρ/(4√L)` of the centre for the pulled-back metric at the
shifted time `w - τ_k` lies in `M'` (`L = distortion n`). -/
theorem eventually_mem_space_of_pullback_lt (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α) {ρ ρK : ℝ} (hρ : 0 < ρ) (hρK : ρ ≤ ρK)
    (hK : IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      ρK))
    (hsp : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain) ρ ⊆ D.space) :
    ∀ᶠ k in atTop, ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
      riemannianEDistOf (L.pullback k (w - τ (L.sub k))) ⟨L.center, L.center_mem⟩ q <
        ENNReal.ofReal (ρ / (4 * Real.sqrt (distortion n))) → q ∈ D.space := by
  filter_upwards [ChartFlowLimit.eventually_ball_pullback_subset_ball_limit_zero hb L hρ hρK hK]
    with k hk w hw q hq
  exact hsp (hk _ (Ioo_subset_Icc_self (D.window k w hw)) hq)

end Lemma923Map.Realization


/-! ### UC1: the chart realization of uniform shape -/

namespace Lemma923Map

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- **UC1: the chart realization of Lemma 9.23 with explicit window, room and `M'`** (status P).
In the setting of Section 9.4, let `x_i → x_∞` within `𝔉`, let `s₀ < t(x_∞) < s'` be times of
`I^∞`, and let `ψ_k` be regular charts of `X^{φ₀ k}` of dimension `n` through `x_{φ₀ k}` whose
chart flows satisfy the bounds of Definition 9.20 at `(r, α)` and whose time intervals are
neighbourhoods of `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]`. Then the chart flows have a local flow
limit `L` (UC0, `exists_chartFlowLimit_twoSided_all`: capture radius `r₂/8`,
`r₂ = terminalRadius n r`, ball radius `4 √L r`, `L = distortion n`) with a realization `D` which
is the chart realization of the chart data (as in `exists_chartRealization_of_chartFlows`), and:
- **window** (`Setting.exists_window_between` with `δ = r²/3`): `D.lo ≤ T - δ_w` and
  `T + δ_w ≤ D.hi`, `δ_w = windowMargin s₀ T s' (r²/3)`, `T = t(x_∞)`, and `D.hi - D.lo ≤ r²/3`;
- **room**: `D.ρ₀ = uniformRoomRadius n r`;
- **`M'`**: the closed limit ball of radius `r/4` about the centre at the base time `0` (the time
  `T`) is compact, and `M' = D.space` is the limit ball of radius `uniformSpaceRadius n r` about
  the centre at the base time (`ChartFlowLimit.exists_room_uniform`).

Every size depends only on `n`, `r`, `s₀`, `T` and `s'`. Every dimension `n` is allowed
(dimension `0` through the static point of `exists_chartFlowLimit_twoSided_all`). -/
theorem exists_chartRealization_of_chartFlows_uniform (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {s₀ s' : ℝ} (hs₀ : s₀ ∈ I none) (hs' : s' ∈ I none) (hs₀T : s₀ < xInf.time)
    (hTs' : (xInf.time : ℝ) < s') {n : ℕ} {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀)
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (ht : ∀ k, ((xs (φ₀ k)).time : ℝ) ∈ (ψ k).times)
    (happ : ∀ k, (ψ k).toSpaceTime (yk k, ⟨_, ht k⟩) = xs (φ₀ k))
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)),
      ∃ D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs,
        D.IsChartRealization ψ hn yk ∧
        D.lo ≤ (xInf.time : ℝ) - windowMargin s₀ xInf.time s' (r ^ 2 / 3) ∧
        (xInf.time : ℝ) + windowMargin s₀ xInf.time s' (r ^ 2 / 3) ≤ D.hi ∧
        D.hi - D.lo ≤ r ^ 2 / 3 ∧
        D.ρ₀ = uniformRoomRadius n r ∧
        IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (r / 4)) ∧
        D.space =
          riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (uniformSpaceRadius n r) := by
  -- the chart flows
  let cf : ∀ k, ChartFlow.{u} (ψ k).dim := fun k => (ψ k).toChartFlow (yk k) (xs (φ₀ k)).time
  let c : ℕ → ChartFlow.{u} n := fun k => (cf k).castDim (hn k)
  have hct (k : ℕ) : (c k).time = ((xs (φ₀ k)).time : ℝ) := ChartFlow.time_cast _ _
  obtain ⟨L₀, -, hK₀, -, -⟩ := exists_chartFlowLimit_twoSided_all c hr hα hb
  -- the time-wise subsequence
  obtain ⟨κ, hκ, E, hE, htw⟩ := hS.exists_timewise (hφ₀.comp L₀.strictMono_sub)
  let L₁ := L₀.restrict κ hκ
  -- the neighbourhood `M'` and the uniform room
  obtain ⟨hsc, hcs, N₁, hroom⟩ := ChartFlowLimit.exists_room_uniform hb L₁ hK₀
  let space : Set L₁.domain :=
    riemannianBallOf (L₁.limit 0) ⟨L₁.center, L₁.center_mem⟩ (uniformSpaceRadius n r)
  have hso : IsOpen space := isOpen_riemannianBallOf _ _ _
  have hρ₀ : 0 < uniformRoomRadius n r := uniformRoomRadius_pos hr
  have hρ₀r : uniformRoomRadius n r ≤ r := min_le_left _ _
  -- the window
  have hτ : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ J).1 hconv).1
  obtain ⟨lo, hi, hT, hlen, hbelow, hnone, hev, -, -, hlom, hhim⟩ :=
    hS.exists_window_between hs₀ hs' hs₀T hTs' hτ (δ := r ^ 2 / 3) (by positivity)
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
    constructor <;> linarith [pow_pos hr 2]
  have hroomL (k : ℕ) {w : ℝ} (hw : w ∈ Ioo lo hi) (p : L.domain) (hp : p ∈ closure space) :
      riemannianBallOf ((c (L.sub k)).metric w) (L.domainMap k p) (3 * uniformRoomRadius n r) ⊆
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
    constructor <;> linarith [pow_pos hr 2]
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
      IsCompact (closure (riemannianBallOf ((ψ (L.sub k)).metric w) (toC k p)
        (uniformRoomRadius n r))) ∧
      ∀ z, riemannianEDistOf (I := 𝓡 (ψ (L.sub k)).dim) ((ψ (L.sub k)).metric w) (toC k p) z <
          ENNReal.ofReal (uniformRoomRadius n r) →
        ∃ q : L.domain, toC k q = z ∧
          riemannianEDistOf (L.pullback k (w - (xs (φ₀ (L.sub k))).time)) p q =
            riemannianEDistOf (I := 𝓡 (ψ (L.sub k)).dim) ((ψ (L.sub k)).metric w)
              (toC k p) z := by
    intro k w hw p hp
    have hroomk := hroomL k hw p hp
    refine ⟨(ChartFlow.isCompact_closure_riemannianBallOf_uncast (hn (L.sub k)) (cf (L.sub k))
      w (uniformRoomRadius n r) (L.domainMap k p : (c (L.sub k)).Carrier)).2 ?_, ?_⟩
    · exact (hb (L.sub k)).isCompact_closure.of_isClosed_subset isClosed_closure
        (closure_mono ((riemannianBallOf_mono _ _ (by linarith)).trans
          (hroomk.trans inter_subset_right)))
    · refine (ChartFlow.forall_riemannianEDistOf_uncast_iff (hn (L.sub k)) (cf (L.sub k)) w
        (uniformRoomRadius n r) (L.domainMap k p : (c (L.sub k)).Carrier)
        (fun z e => ∃ q : L.domain, toC k q = z ∧
          riemannianEDistOf (L.pullback k (w - (xs (φ₀ (L.sub k))).time)) p q = e)).2
        fun z hz => ?_
      obtain ⟨q, hq, heq⟩ := ChartFlowLimit.riemannianEDistOf_pullback_eq L k hρ₀ p
        (hroomk.trans inter_subset_left) hz
      have e : w - (c (L.sub k)).time = w - ((xs (φ₀ (L.sub k))).time : ℝ) := by rw [hct]
      rw [e] at heq
      exact ⟨q, congrArg ((cf (L.sub k)).uncast (hn (L.sub k))) hq, heq⟩
  have hcurv : ∀ k, ∀ p ∈ closure space, ∀ w₁ ∈ Ioo lo hi, ∀ w₂ ∈ Ioo lo hi, w₁ ≤ w₂ →
      ∀ z ∈ Bamler.StdParabolic.parabolicNbhd (ψ (L.sub k)).metric (toC k p) w₂
        (uniformRoomRadius n r) (-(w₂ - w₁)),
        curvDerivNorm 0 ((ψ (L.sub k)).metric z.1) z.2 ≤ (uniformRoomRadius n r ^ 2)⁻¹ := by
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
    ρ₀ := uniformRoomRadius n r
    ρ₀_pos := hρ₀
    room := hroom'
    curvature := hcurv }, Realization.IsChartRealization.of_chartTriple_eq fun _ => rfl, hlom,
    hhim, hlen, rfl, hK₀, rfl⟩

/-- **UC1 and UC6: the chart realization of Lemma 9.23 of uniform shape** (status P; the export
for UC4). Under the hypotheses of `exists_chartRealization_of_chartFlows_uniform`, its realization
`D` of UC0's local flow limit `L` satisfies, besides the window, room and `M'` clauses:
- `4 (hi - lo)/ρ₀² ≤ 4 (r²/3)/ρ₀²` with `ρ₀ = uniformRoomRadius n r`, and
  `uniformLimitBallRadius n r ≤ D.ρ₀`;
- **UC6, limit form**: at every window time `w`, the closed `g'_w`-ball of radius
  `uniformLimitBallRadius n r` about the centre is compact and lies in `M'`
  (`Realization.isCompact_closedBall_limitMetric_subset_space`);
- **UC6, stage form**: for all large `k`, at every window time `w`, every point within
  `uniformStageBallRadius n r` of the centre for the pulled-back metric at the time
  `w - t(x_{φ₀ (L.sub k)})` lies in `M'` (`Realization.eventually_mem_space_of_pullback_lt`).

Every size depends only on `n`, `r`, `s₀`, `t(x_∞)` and `s'`. -/
theorem exists_chartRealization_of_chartFlows_uniformShape (hS : Setting P C J H)
    {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {s₀ s' : ℝ} (hs₀ : s₀ ∈ I none) (hs' : s' ∈ I none) (hs₀T : s₀ < xInf.time)
    (hTs' : (xInf.time : ℝ) < s') {n : ℕ} {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀)
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (ht : ∀ k, ((xs (φ₀ k)).time : ℝ) ∈ (ψ k).times)
    (happ : ∀ k, (ψ k).toSpaceTime (yk k, ⟨_, ht k⟩) = xs (φ₀ k))
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∃ L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
        hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)),
      ∃ D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs,
        D.IsChartRealization ψ hn yk ∧
        D.lo ≤ (xInf.time : ℝ) - windowMargin s₀ xInf.time s' (r ^ 2 / 3) ∧
        (xInf.time : ℝ) + windowMargin s₀ xInf.time s' (r ^ 2 / 3) ≤ D.hi ∧
        D.hi - D.lo ≤ r ^ 2 / 3 ∧
        D.ρ₀ = uniformRoomRadius n r ∧
        4 * (D.hi - D.lo) / D.ρ₀ ^ 2 ≤ 4 * (r ^ 2 / 3) / uniformRoomRadius n r ^ 2 ∧
        uniformLimitBallRadius n r ≤ D.ρ₀ ∧
        IsCompact (riemannianClosedBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (r / 4)) ∧
        D.space = riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (uniformSpaceRadius n r) ∧
        (∀ w ∈ Ioo D.lo D.hi,
          IsCompact (riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩
            (uniformLimitBallRadius n r)) ∧
          riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩
            (uniformLimitBallRadius n r) ⊆ D.space) ∧
        ∀ᶠ k in atTop, ∀ w ∈ Ioo D.lo D.hi, ∀ q : L.domain,
          riemannianEDistOf (L.pullback k (w - (xs (φ₀ (L.sub k))).time))
              ⟨L.center, L.center_mem⟩ q < ENNReal.ofReal (uniformStageBallRadius n r) →
            q ∈ D.space := by
  obtain ⟨L, D, hC, hlo, hhi, hlen, hρ₀, hK, hsp⟩ :=
    exists_chartRealization_of_chartFlows_uniform hS hconv hs₀ hs' hs₀T hTs' hr hα hφ₀ ψ hn yk
      ht happ hb hwk
  have hρM := uniformSpaceRadius_pos (n := n) hr
  have hρM8 := uniformSpaceRadius_le n r
  refine ⟨L, D, hC, hlo, hhi, hlen, hρ₀, ?_, ?_, hK, hsp, fun w hw => ?_, ?_⟩
  · rw [hρ₀]
    gcongr
  · rw [hρ₀]
    exact uniformLimitBallRadius_le_uniformRoomRadius hr
  · exact D.isCompact_closedBall_limitMetric_subset_space hb hρM (by linarith) hK hsp.symm.subset
      hw
  · exact D.eventually_mem_space_of_pullback_lt hb hρM (by linarith) hK hsp.symm.subset

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence

end
