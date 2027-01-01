/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartFlowBoundsShift
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAdapter
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMassPos

/-!
# UC-H: uniform stage bounds for the atlas member built from Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4:
Definition 9.20 (the bounds at the points `x_i`), Theorem 9.21 (`Thm_smooth_convergence`, its
domain clause "`R*` is open and `R* ⊆ R^∞`") and Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5465). Route A′ to the domain clause (the related development, the
lead's contract) asks L7-W to export, besides `x_∞ ∈ R^∞`, a bounded uniform chart clause: one
neighbourhood `W` of `x_∞` and one scale `ρ`, both independent of the subsequence, such that every
atlas member has the bounds of Definition 9.20 at scale `ρ` at the stage chart points over the
chart points of `W` (`ConvergenceChart.StageBoundsOn`, lead-side). This file is lane UC-H of that
contract (plan the project notes): the clause for A0d's member
`KernelExtension.toConvergenceChart` (limit chart `φ_∞ = X.toRegularChart hheat hconj`, stage
charts `D.chart ∘ Φ.d`, stage maps `q ↦ D.toCarrier (Φ.d k) q.down`), on
`W = P^*(x_∞; ρ_W)`.

The clause reads only the triple `(lim, chart, toCarrier)`. Its data-level name is lead-side (lane
P-G2, not yet integrated), so the conclusions below are its body written out over that triple; a
one-line wrapper states them in the named form once it is integrated.

## Route

At a chart point `(p, t)` of `W`:
1. the located UC7 (UC-F′, `KernelExtension.parabolicBall_subset_image_of_uniformShape`) and the
   injectivity of `φ_∞` give `d_{g'_t}(c, p) ≤ C_s ρ_W` and `|t - t(x_∞)| ≤ ρ_W²`;
2. at the base time `0` of the limit flow the distance grows by at most `√(3L)`
   (`ChartFlowLimit.riemannianEDistOf_limit_zero_le`), so a neighbourhood of `p` lies in the closed
   limit ball of radius `δ = min (ρ/4) (ρu/2)`;
3. for all large `k` this ball lies within `4δ ≤ ρ` of the centre for the pulled-back metric at the
   base time (`Lemma923Map.eventually_riemannianEDistOf_pullback_lt_of_isCompact`, compactness from
   `UniformShape`), hence, by `Realization.dist_le` at the base time `t_k`, the stage chart point is
   within `ρ` of the image of the centre at `t_k`;
4. the base bounds of Definition 9.20 at the image of the centre (UC-D's `hb`, moved along the
   chart link, `IsChartRealization.bounds_base`) shift to the stage chart point and every time
   within `ρ²` of `t_k` by L-SH (`ChartFlow.exists_bounds_shift_all`);
5. the window `[s - ρ², s + ρ²]` lies in `[t(x_∞) - δu, t(x_∞) + δu] ⊆ [lo, hi]`, inside the open
   stage times (`Realization.window_openTimes`).

L-SH gives the bounds at one scale `r'(n, r, α)` per dimension. A scale `ρ` independent of the
subsequence must work for every chart dimension `n ≤ ⌊H/4⌋` and satisfy `ρ² < δu`, so it lies below
`r'(n, r, α)`: the bounds of Definition 9.20 pass to smaller scales at the same point
(`ChartFlow.bounds_of_lt`, the boundary-radius Bishop–Gromov step
`ChartRealization.le_volume_ball_of_isCompact_closure`).

## Main definitions

- `ChartFlow.ShiftBounds n r α r' α'`: the conclusion of L-SH at the scales `(r, α) ↦ (r', α')`.

## Main results

- `ChartFlow.bounds_of_lt`: the bounds of Definition 9.20 at scale `r` give those at every scale
  `0 < ρ < r`, at the same point and time, with an explicit volume constant.
- `ChartFlow.ShiftBounds.of_eq`, `ChartFlow.ShiftBounds.mono`, `ChartFlow.ShiftBounds.exists_of_le`,
  `ChartFlow.exists_shiftBounds_of_le`, `ChartFlow.exists_uniform_shiftBounds`: L-SH at every
  scale `ρ ∈ (0, ρ₀]`, uniformly in the dimensions `n ≤ N`.
- `Lemma923Map.Realization.eventually_stageBounds`: the core, at the level of the realization;
  `…_of_base` takes the distance at the base time `t(x_∞)`.
- `Lemma923Map.Realization.IsChartRealization.bounds_base`: the base bounds of a chart realization
  at the image of the centre, from the chart data.
- `Lemma923Map.KernelExtension.stageBounds_parabolicBall`,
  `Lemma923Map.KernelExtension.stageBounds_parabolicBall_of_isChartRealization`: **UC-H** for the
  member triple, on `P^*(x_∞; ρ_W)`.
- `Lemma923Map.exists_uniform_stageScales`: the scales `ρ` and `ρ_W` fixed before the subsequence.
- `Witness.exists_uniform_chartRealization_stageBounds`: **UC-H, σ-uniform** (with UC-D2): UC4
  with the dimension bound, plus, before `σ`, `ρ` and a bound `ρW₀` such that for every
  `0 < ρ_W ≤ ρW₀` the ball `P^*(x_∞; ρ_W)` lies in the image of `φ_∞` and has the stage bounds at
  scale `ρ`, for every limit map and kernel extension, along every subsequence.

## Labels

`stageBounds_parabolicBall` and `stageBounds_parabolicBall_of_isChartRealization` are **C given
`HeatField`, `ConjugateField`, `UniformShape δu ρu A'`, the base bounds (for the second form:
`IsChartRealization` and `hb`), `ShiftBounds` and the four `ρ_W` conditions**, on the
statement-level grounds of `φ_∞` (corrected domain: the open window `(lo, hi)` and
`M' = D.space`), on `MassPos` through `Φ`. `Witness.exists_uniform_chartRealization_stageBounds`
is **C**, from `Setting`, a `Witness` and `t(x_∞) < sup I^∞`, on the same grounds; its stage clause
is given `HeatField` and `ConjugateField`; for chart realizations both hold in every dimension
(L6b's `heatField_of_isChartRealization`; `conjugateField_of_isChartRealization_all`, IC-116).
`ChartFlow.bounds_of_lt`, the `ShiftBounds` lemmas, `IsChartRealization.bounds_base` and the
scales `exists_uniform_stageScales` are **P**; `Realization.eventually_stageBounds` and
`Realization.eventually_stageBounds_of_base` are **P** given their hypotheses; `ShiftBounds` is a
definition (D). There is no K (R-AIR16 F2).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

/-! ### The bounds of Definition 9.20 at smaller scales and nearby points -/

namespace Bamler.MetricFlow.SmoothConvergence.ChartFlow

/-- **The conclusion of L-SH at given scales** (`exists_bounds_shift_all`): every chart flow with
the bounds of Definition 9.20 at `(r, α)` has the bounds at `(r', α')` at every point within `r'`
of its base point and every time within `r'²` of its base time. -/
def ShiftBounds (n : ℕ) (r α r' α' : ℝ) : Prop :=
  ∀ c : ChartFlow.{u} n, c.Bounds r α →
    ∀ z ∈ riemannianBallOf (c.metric c.time) c.point r',
      ∀ s ∈ Icc (c.time - r' ^ 2) (c.time + r' ^ 2),
        ({ c with point := z, time := s } : ChartFlow.{u} n).Bounds r' α'

/-- `ShiftBounds` transported along an equality of dimensions. -/
theorem ShiftBounds.of_eq {d n : ℕ} (h : d = n) {r α r' α' : ℝ}
    (hs : ShiftBounds.{u} n r α r' α') : ShiftBounds.{u} d r α r' α' := by
  subst h
  exact hs

/-- **The bounds of Definition 9.20 pass to smaller scales** (label P): at the same point and
time, `Bounds r α` gives `Bounds ρ (ballVolumeConstant n (r/2) α (ρ/2))` for `0 < ρ < r`. The
window, the relatively compact ball and the curvature bound are monotone in the scale; the volume
of `B(y, ρ/2)` is bounded below by the boundary-radius Bishop–Gromov step
`ChartRealization.le_volume_ball_of_isCompact_closure` at `R = r/2`, where
`|Rm| ≤ r⁻² ≤ (r/2)⁻²`. -/
theorem bounds_of_lt {n : ℕ} {c : ChartFlow.{u} n} {r α ρ : ℝ} (hb : c.Bounds r α)
    (hα : 0 < α) (hρ : 0 < ρ) (hρr : ρ < r) :
    c.Bounds ρ (ChartRealization.ballVolumeConstant n (r / 2) α (ρ / 2)) := by
  have hr : 0 < r := hρ.trans hρr
  have hsq : ρ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ.le hρr.le 2
  have hwin : Icc (c.time - ρ ^ 2) (c.time + ρ ^ 2) ⊆ Icc (c.time - r ^ 2) (c.time + r ^ 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hinv : (r ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
  refine ⟨hb.isRicciFlowOn.mono hwin, ?_, fun s hs z hz => ?_, ?_⟩
  · exact hb.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (riemannianBallOf_mono _ _ hρr.le))
  · exact (hb.curvature s (hwin hs) z (riemannianBallOf_mono _ _ hρr.le hz)).trans hinv
  · have hinv2 : (r ^ 2)⁻¹ ≤ ((r / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    refine ChartRealization.le_volume_ball_of_isCompact_closure (c.metric c.time) c.point
      (half_pos hr) hα (half_pos hρ) (by linarith)
      (fun a ha => hb.isCompact_closure.of_isClosed_subset isClosed_closure
        (closure_mono (riemannianBallOf_mono _ _ (by linarith)))) (fun z hz => ?_) hb.volume
    exact (hb.curvature c.time ⟨by linarith [sq_nonneg r], by linarith [sq_nonneg r]⟩ z
      (riemannianBallOf_mono _ _ (by linarith) hz)).trans hinv2

/-- **`ShiftBounds` at a smaller scale** (label P): the shift to `(r', α')` gives the shift to
`(ρ, ballVolumeConstant n (r'/2) α' (ρ/2))` for `0 < ρ < r'` (`bounds_of_lt`). -/
theorem ShiftBounds.mono {n : ℕ} {r α r' α' ρ : ℝ} (h : ShiftBounds.{u} n r α r' α')
    (hα' : 0 < α') (hρ : 0 < ρ) (hρr' : ρ < r') :
    ShiftBounds.{u} n r α ρ (ChartRealization.ballVolumeConstant n (r' / 2) α' (ρ / 2)) := by
  intro c hc z hz s hs
  have hsq : ρ ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ hρ.le hρr'.le 2
  exact bounds_of_lt (h c hc z (riemannianBallOf_mono _ _ hρr'.le hz) s
    ⟨by linarith [hs.1], by linarith [hs.2]⟩) hα' hρ hρr'

/-- **`ShiftBounds` at every scale `0 < ρ ≤ r'`**, with some positive volume constant (label P). -/
theorem ShiftBounds.exists_of_le {n : ℕ} {r α r' α' ρ : ℝ} (h : ShiftBounds.{u} n r α r' α')
    (hr' : 0 < r') (hα' : 0 < α') (hρ : 0 < ρ) (hρr' : ρ ≤ r') :
    ∃ α'' : ℝ, 0 < α'' ∧ ShiftBounds.{u} n r α ρ α'' := by
  rcases hρr'.lt_or_eq with hlt | rfl
  · exact ⟨_, ChartRealization.ballVolumeConstant_pos n (half_pos hr') hα' (half_pos hρ),
      h.mono hα' hρ hlt⟩
  · exact ⟨α', hα', h⟩

/-- **L-SH at every small scale** (label P): for `r, α > 0` there is `r₀ > 0`, depending only on
`(n, r, α)`, such that every `ρ ∈ (0, r₀]` has the shift bounds with some volume constant
(`exists_bounds_shift_all` and `ShiftBounds.exists_of_le`). -/
theorem exists_shiftBounds_of_le (n : ℕ) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ ∈ Ioc 0 r₀, ∃ α' : ℝ, 0 < α' ∧ ShiftBounds.{u} n r α ρ α' := by
  obtain ⟨r', hr', -, α', hα', h⟩ := exists_bounds_shift_all.{u} (n := n) hr hα
  exact ⟨r', hr', fun ρ hρ => ShiftBounds.exists_of_le h hr' hα' hρ.1 hρ.2⟩

/-- **L-SH uniformly in the dimension** (label P): for `r, α > 0` and `N`, one `ρ₀ > 0` (the
minimum over `d ≤ N` of the scales `r'(d, r, α)` of L-SH) such that every `ρ ∈ (0, ρ₀]` has the
shift bounds in every dimension `n ≤ N`, with a volume constant depending on `n`. -/
theorem exists_uniform_shiftBounds (N : ℕ) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∀ n ≤ N,
      ∃ α' : ℝ, 0 < α' ∧ ShiftBounds.{u} n r α ρ α' := by
  choose r₀ hr₀ h using fun d : ℕ => exists_shiftBounds_of_le.{u} d hr hα
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨(Finset.range (N + 1)).inf' hne r₀, (Finset.lt_inf'_iff hne).2 fun d _ => hr₀ d,
    fun ρ hρ n hn => h n ρ ⟨hρ.1, hρ.2.trans ?_⟩⟩
  exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

end Bamler.MetricFlow.SmoothConvergence.ChartFlow

/-! ### The core, for a realization of a local flow limit of chart flows -/

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

namespace Realization

variable {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}
  {L : ChartFlowLimit c hr r₁ R₁} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **UC-H, core at the base time** (label P). The core `eventually_stageBounds` with the
distance of `p₀` from the centre measured at the base time `t(x_∞)`, in `L.limit 0`
(`= D.limitMetric t(x_∞)`): if it is at most `R₀` with `0 ≤ R₀ < min (ρ/4) (ρu/2)`,
`|t₀ - t(x_∞)| < ρ²` and `|t₀ - t(x_∞)| + ρ² < δu`, then for `(q, s)` near `(p₀, t₀)` and all large
`k` the stage chart flow at `(toCarrier k q, s)` has the bounds at `(ρ, α')` and
`[s - ρ², s + ρ²]` lies in the open stage times. No time distortion enters, so neither the
bounds of the chart flows nor `t₀ ∈ (lo, hi)` is needed. -/
theorem eventually_stageBounds_of_base (D : Realization P C J H L τ xInf xs)
    (hdim : ∀ k, (D.chart k).dim = n)
    (hbase : ∀ k, ((D.chart k).toChartFlow (D.toCarrier k ⟨L.center, L.center_mem⟩)
      (τ (L.sub k))).Bounds r α)
    {δu ρu A' : ℝ} (hsh : D.UniformShape δu ρu A') {ρ α' : ℝ}
    (hshift : ShiftBounds.{u} n r α ρ α')
    {p₀ : L.domain} {t₀ R₀ : ℝ} (hR0 : 0 ≤ R₀)
    (hp₀ : riemannianEDistOf (L.limit 0) ⟨L.center, L.center_mem⟩ p₀ ≤ ENNReal.ofReal R₀)
    (hR : R₀ < min (ρ / 4) (ρu / 2))
    (ht₁ : |t₀ - xInf.time| < ρ ^ 2) (ht₂ : |t₀ - xInf.time| + ρ ^ 2 < δu) :
    ∀ᶠ y : (L.domain × ℝ) × ℕ in 𝓝 (p₀, t₀) ×ˢ atTop,
      ((D.chart y.2).toChartFlow (D.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α' ∧
        Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart y.2).openTimes := by
  set c₀ : L.domain := ⟨L.center, L.center_mem⟩ with hc₀
  set δ : ℝ := min (ρ / 4) (ρu / 2) with hδdef
  have hδ : 0 < δ := hR0.trans_lt hR
  have hδρ : 4 * δ ≤ ρ := by have := min_le_left (ρ / 4) (ρu / 2); linarith
  have hδρu : 2 * δ ≤ ρu := by have := min_le_right (ρ / 4) (ρu / 2); linarith
  have h0 : riemannianEDistOf (L.limit 0) c₀ p₀ ≤ ENNReal.ofReal R₀ := hp₀
  -- a neighbourhood of `p₀` inside the closed limit ball of radius `δ` at the base time
  set ε : ℝ := δ - R₀ with hεdef
  have hε : 0 < ε := by linarith
  have hU : riemannianBallOf (L.limit 0) p₀ ε ∈ 𝓝 p₀ := by
    refine (isOpen_riemannianBallOf _ _ _).mem_nhds ?_
    change riemannianEDistOf _ p₀ p₀ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hε
  have hUsub : ∀ q ∈ riemannianBallOf (L.limit 0) p₀ ε,
      q ∈ riemannianClosedBallOf (L.limit 0) c₀ δ := by
    intro q hq
    change riemannianEDistOf _ c₀ q ≤ ENNReal.ofReal δ
    calc riemannianEDistOf (L.limit 0) c₀ q
        ≤ riemannianEDistOf (L.limit 0) c₀ p₀ + riemannianEDistOf (L.limit 0) p₀ q :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (R₀) + ENNReal.ofReal ε := add_le_add h0 (le_of_lt hq)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add hR0 hε.le]
          congr 1
          ring
  -- the stages at the base time, with one threshold in `k`
  have hK : IsCompact (riemannianClosedBallOf (L.limit 0) c₀ ρu) := by
    have h := (hsh.closedBall _ D.time_mem).1
    simpa only [Realization.limitMetric, sub_self] using h
  have hpull := eventually_riemannianEDistOf_pullback_lt_of_isCompact L
    (ChartFlowLimit.zero_mem_window hr) hδ hδρu hK
  -- the base times converge to `t(x_∞)`
  set a : ℝ := ρ ^ 2 - |t₀ - xInf.time| with ha
  set b : ℝ := δu - |t₀ - xInf.time| - ρ ^ 2 with hbdef
  set η : ℝ := min a b / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min (by linarith) (by linarith))
  have hηa : 2 * η ≤ a := by have := min_le_left a b; linarith
  have hηb : 2 * η ≤ b := by have := min_le_right a b; linarith
  have hτ : ∀ᶠ k in atTop, |τ (L.sub k) - xInf.time| < η := by
    filter_upwards [(Metric.tendsto_nhds.1 D.tendsto_base_time) η hη] with k hk
    rwa [Real.dist_eq] at hk
  have hτm : ∀ᶠ k in atTop, τ (L.sub k) ∈ Ioo D.lo D.hi :=
    D.tendsto_base_time (Ioo_mem_nhds D.time_mem.1 D.time_mem.2)
  have hnear : ∀ᶠ x : L.domain × ℝ in 𝓝 (p₀, t₀),
      x.1 ∈ riemannianBallOf (L.limit 0) p₀ ε ∧ |x.2 - t₀| < η := by
    filter_upwards [prod_mem_nhds hU (Metric.ball_mem_nhds t₀ hη)] with x hx
    exact ⟨hx.1, by have h := hx.2; rwa [Metric.mem_ball, Real.dist_eq] at h⟩
  filter_upwards [hnear.prod_mk (hpull.and (hτ.and hτm))] with y hy
  obtain ⟨⟨hq, hs⟩, hk, hτk, hτkm⟩ := hy
  have hs1 := abs_lt.1 hs
  have hτ1 := abs_lt.1 hτk
  have hT1 := le_abs_self (t₀ - xInf.time)
  have hT2 := neg_abs_le (t₀ - xInf.time)
  refine ⟨?_, fun w hw => D.window_openTimes y.2 ⟨?_, ?_⟩⟩
  · -- the stage distance at the base time, then L-SH
    have hd := D.dist_le y.2 _ hτkm c₀ y.1.1
    rw [sub_self] at hd
    have hdist : riemannianEDistOf ((D.chart y.2).metric (τ (L.sub y.2)))
        (D.toCarrier y.2 c₀) (D.toCarrier y.2 y.1.1) < ENNReal.ofReal ρ :=
      hd.trans_lt ((hk y.1.1 (hUsub _ hq)).trans_le (ENNReal.ofReal_le_ofReal hδρ))
    have hst : y.1.2 ∈ Icc (τ (L.sub y.2) - ρ ^ 2) (τ (L.sub y.2) + ρ ^ 2) :=
      ⟨by linarith, by linarith⟩
    exact (hshift.of_eq (hdim y.2)) _ (hbase y.2) (D.toCarrier y.2 y.1.1) hdist y.1.2 hst
  · linarith [hw.1, hsh.lo_le]
  · linarith [hw.2, hsh.le_hi]

/-- **UC-H, core** (label P). Let `D` be a realization of a local flow limit `L` of chart flows
with the bounds of Definition 9.20 at `(r, α)`, with charts of dimension `n`, base bounds `hbase`
at the images of the centre at the base times `τ_k`, and the uniform shape `(δu, ρu, A')`, and let
L-SH hold at the scales `(r, α) ↦ (ρ, α')`. If `p₀` is within `R` of the centre for `g'_{t₀}`,
`√(3L) R < min (ρ/4) (ρu/2)` (`L = distortion n`), `|t₀ - t(x_∞)| < ρ²` and
`|t₀ - t(x_∞)| + ρ² < δu`, then for `(q, s)` near `(p₀, t₀)` and all large `k` the stage chart
flow at `(toCarrier k q, s)` has the bounds at `(ρ, α')` and `[s - ρ², s + ρ²]` lies in the open
stage times. The distance at `t₀` is moved to the base time by the time distortion, then
`eventually_stageBounds_of_base` applies. -/
theorem eventually_stageBounds (D : Realization P C J H L τ xInf xs)
    (hb : ∀ i, (c i).Bounds r α) (hdim : ∀ k, (D.chart k).dim = n)
    (hbase : ∀ k, ((D.chart k).toChartFlow (D.toCarrier k ⟨L.center, L.center_mem⟩)
      (τ (L.sub k))).Bounds r α)
    {δu ρu A' : ℝ} (hsh : D.UniformShape δu ρu A') {ρ α' : ℝ}
    (hshift : ShiftBounds.{u} n r α ρ α')
    {p₀ : L.domain} {t₀ R : ℝ} (ht₀ : t₀ ∈ Ioo D.lo D.hi) (hR0 : 0 ≤ R)
    (hp₀ : riemannianEDistOf (D.limitMetric t₀) ⟨L.center, L.center_mem⟩ p₀ ≤ ENNReal.ofReal R)
    (hR : Real.sqrt (3 * distortion n) * R < min (ρ / 4) (ρu / 2))
    (ht₁ : |t₀ - xInf.time| < ρ ^ 2) (ht₂ : |t₀ - xInf.time| + ρ ^ 2 < δu) :
    ∀ᶠ y : (L.domain × ℝ) × ℕ in 𝓝 (p₀, t₀) ×ˢ atTop,
      ((D.chart y.2).toChartFlow (D.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α' ∧
        Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart y.2).openTimes := by
  set Λ : ℝ := Real.sqrt (3 * distortion n) with hΛdef
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  refine D.eventually_stageBounds_of_base hdim hbase hsh hshift (mul_nonneg hΛ hR0) ?_ hR ht₁ ht₂
  calc riemannianEDistOf (L.limit 0) ⟨L.center, L.center_mem⟩ p₀
      ≤ ENNReal.ofReal Λ *
          riemannianEDistOf (L.limit (t₀ - xInf.time)) ⟨L.center, L.center_mem⟩ p₀ :=
        ChartFlowLimit.riemannianEDistOf_limit_zero_le hb L (D.sub_time_mem_Icc ht₀) _ p₀
    _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal R := by gcongr; exact hp₀
    _ = ENNReal.ofReal (Λ * R) := (ENNReal.ofReal_mul hΛ).symm

end Realization

/-! ### The base bounds of a chart realization -/

section ChartRealization

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **The base bounds of a chart realization** (label P): the bounds of Definition 9.20 of the
chart data (on the chart flows transported along `castDim`) give those of the realization's own
`k`-th chart at the image of the centre and the base time `t(x_{φ₀ (L.sub k)})`, through the chart
link (`transport_chartTriple`), `ChartFlowLimit.toChart_center` and `ChartFlow.bounds_cast`. -/
theorem Realization.IsChartRealization.bounds_base (hC : D.IsChartRealization ψ hn yk) {α : ℝ}
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    (k : ℕ) :
    ((D.chart k).toChartFlow (D.toCarrier k ⟨L.center, L.center_mem⟩)
      ((xs (φ₀ (L.sub k))).time : ℝ)).Bounds r α :=
  hC.transport_chartTriple (fun T => (T.2.1.toChartFlow (T.2.2 ⟨L.center, L.center_mem⟩)
    ((xs (φ₀ (L.sub k))).time : ℝ)).Bounds r α) k (by
      change ((ψ (L.sub k)).toChartFlow (L.toChart k ⟨L.center, L.center_mem⟩)
        ((xs (φ₀ (L.sub k))).time : ℝ)).Bounds r α
      rw [ChartFlowLimit.toChart_center]
      exact (ChartFlow.bounds_cast _ _).1 (hb (L.sub k)))

end ChartRealization

/-! ### UC-H for the member triple -/

namespace KernelExtension

section Triple

variable {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}
  {L : ChartFlowLimit c hr r₁ R₁} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **UC-H for the member triple** (label C given its hypotheses; see the module Labels). For the
triple `(φ_∞, D.chart ∘ Φ.d, q ↦ D.toCarrier (Φ.d k) q.down)` of A0d's member: at every chart point
`(p, t)` of `φ_∞` mapped into `P^*(x_∞; ρ_W)` there is `α' > 0` (here independent of the point) such
that, for chart coordinates `(q, s)` near `(p, t)` and all large `k`, the stage chart flow at
`(toCarrier k q, s)` has the bounds of Definition 9.20 at `(ρ, α')` and `[s - ρ², s + ρ²]` lies in
the open stage times. Hypotheses: the bounds of the chart flows of `L`, the base bounds of the
realization at the images of the centre, the uniform shape `(δu, ρu, A')`, L-SH at the scales `(r,
α) ↦ (ρ, α')`, and four numerical conditions on `ρ_W` involving only `n`, `H`, `δu`, `ρu`, `A'` and
`ρ`. The conclusion is the body of the contract's `StageBoundsOn` for this triple. -/
theorem stageBounds_parabolicBall (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (hb : ∀ i, (c i).Bounds r α) (hdim : ∀ k, (D.chart k).dim = n)
    (hbase : ∀ k, ((D.chart k).toChartFlow (D.toCarrier k ⟨L.center, L.center_mem⟩)
      (τ (L.sub k))).Bounds r α)
    {δu ρu A' : ℝ} (hsh : D.UniformShape δu ρu A') {ρ α' : ℝ} (hα' : 0 < α')
    (hshift : ShiftBounds.{u} n r α ρ α')
    {ρW : ℝ≥0} (hρW : 0 < ρW) (hρWc : (ρW : ℝ) ≤ centreRadius.{u} H δu ρu A')
    (hρWt : (ρW : ℝ) ^ 2 < ρ ^ 2) (hρWd : (ρW : ℝ) ^ 2 + ρ ^ 2 < δu)
    (hρWs : Real.sqrt (3 * distortion n) * (centreSpreadConst.{u} H A' * ρW) <
      min (ρ / 4) (ρu / 2))
    (hbW : (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times) :
    ∀ (p : (X.toRegularChart hheat hconj).Carrier) (t : (X.toRegularChart hheat hconj).times),
      (X.toRegularChart hheat hconj).toSpaceTime (p, t) ∈
          (P none).flow.parabolicBall xInf ρW hbW →
        ∃ α'' : ℝ, 0 < α'' ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
          ((D.chart (Φ.d y.2)).toChartFlow (D.toCarrier (Φ.d y.2) y.1.1.down.1)
              y.1.2).Bounds ρ α'' ∧
            Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart (Φ.d y.2)).openTimes := by
  intro p t hpt
  refine ⟨α', hα', ?_⟩
  -- the located UC7 and the injectivity of `φ_∞`
  obtain ⟨⟨q₁, t₁⟩, ⟨hd, htT⟩, heq⟩ :=
    X.parabolicBall_subset_image_of_uniformShape hsh hρW hρWc hbW hpt
  have heq' : X.toSpaceTime (q₁, t₁) = X.toSpaceTime (⟨p.down.1, p.down.2⟩, t) := heq
  have hinj := X.injective_toSpaceTime heq'
  have hq₁ : (q₁ : L.domain) = p.down.1 :=
    congrArg (fun z : D.space × Ioo D.lo D.hi => (z.1 : L.domain)) hinj
  have ht₁ : (t₁ : ℝ) = t := congrArg (fun z : D.space × Ioo D.lo D.hi => (z.2 : ℝ)) hinj
  rw [hq₁, ht₁] at hd
  rw [ht₁] at htT
  have hR0 : 0 ≤ centreSpreadConst.{u} H A' * ρW :=
    mul_nonneg (centreSpreadConst_pos.{u} H A').le ρW.2
  have hcore := D.eventually_stageBounds hb hdim hbase hsh hshift (p₀ := p.down.1)
    (t₀ := t) t.2 hR0 hd hρWs (by linarith) (by linarith)
  -- pull the core back along `((q, s), k) ↦ ((q.down, s), Φ.d k)`
  have hcont : Continuous fun x : (X.toRegularChart hheat hconj).Carrier × ℝ =>
      ((x.1.down.1 : L.domain), x.2) :=
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).prodMk
      continuous_snd
  have hT : Tendsto (fun y : ((X.toRegularChart hheat hconj).Carrier × ℝ) × ℕ =>
      (((y.1.1.down.1 : L.domain), y.1.2), Φ.d y.2)) (𝓝 (p, (t : ℝ)) ×ˢ atTop)
      (𝓝 ((p.down.1 : L.domain), (t : ℝ)) ×ˢ atTop) :=
    (hcont.tendsto (p, (t : ℝ))).prodMap Φ.strictMono_d.tendsto_atTop
  exact hT.eventually hcore

end Triple

section ChartRealization

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **UC-H for chart realizations** (label C given its hypotheses; see the module Labels):
`stageBounds_parabolicBall` for a chart realization of chart data with the bounds `hb` of Definition
9.20 (the form exported by UC4, `Witness.exists_uniform_chartRealization_massPos_dim_le`); the
dimension of the charts and the base bounds come from the chart link (`IsChartRealization.dim_eq`,
`IsChartRealization.bounds_base`). The chart windows of UC4 are not needed: the window comes from
`Realization.window_openTimes` and `UniformShape`. -/
theorem stageBounds_parabolicBall_of_isChartRealization (hC : D.IsChartRealization ψ hn yk)
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) {α : ℝ}
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds r α)
    {δu ρu A' : ℝ} (hsh : D.UniformShape δu ρu A') {ρ α' : ℝ} (hα' : 0 < α')
    (hshift : ShiftBounds.{u} n r α ρ α')
    {ρW : ℝ≥0} (hρW : 0 < ρW) (hρWc : (ρW : ℝ) ≤ centreRadius.{u} H δu ρu A')
    (hρWt : (ρW : ℝ) ^ 2 < ρ ^ 2) (hρWd : (ρW : ℝ) ^ 2 + ρ ^ 2 < δu)
    (hρWs : Real.sqrt (3 * distortion n) * (centreSpreadConst.{u} H A' * ρW) <
      min (ρ / 4) (ρu / 2))
    (hbW : (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times) :
    ∀ (p : (X.toRegularChart hheat hconj).Carrier) (t : (X.toRegularChart hheat hconj).times),
      (X.toRegularChart hheat hconj).toSpaceTime (p, t) ∈
          (P none).flow.parabolicBall xInf ρW hbW →
        ∃ α'' : ℝ, 0 < α'' ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
          ((D.chart (Φ.d y.2)).toChartFlow (D.toCarrier (Φ.d y.2) y.1.1.down.1)
              y.1.2).Bounds ρ α'' ∧
            Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart (Φ.d y.2)).openTimes :=
  stageBounds_parabolicBall X hheat hconj hb hC.dim_eq
    (Realization.IsChartRealization.bounds_base hC hb) hsh hα' hshift hρW hρWc hρWt hρWd hρWs hbW

end ChartRealization

end KernelExtension

/-! ### The scales, fixed before the subsequence -/

/-- **The scales of UC-H, fixed before the subsequence** (label P). For `r, α, δu, ρu > 0`, `H`
and a dimension bound `N` there are `ρ > 0`, with the shift bounds of L-SH from `(r, α)` in every
dimension `n ≤ N`, and `ρW₀ > 0` such that every `0 < ρ_W ≤ ρW₀` satisfies the four numerical
conditions of `stageBounds_parabolicBall` in every dimension `n ≤ N`. Here
`ρ = min (ρ₀, √(δu/4))` with `ρ₀` of `ChartFlow.exists_uniform_shiftBounds`, and
`ρW₀ = min (centreRadius H δu ρu A') (min (ρ/2) (min_{d ≤ N} m/(2 √(3 distortion d) C_s)))`,
`m = min (ρ/4) (ρu/2)`, `C_s = centreSpreadConst H A'`. -/
theorem exists_uniform_stageScales (N : ℕ) (H : ℝ≥0) {r α δu ρu A' : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hδu : 0 < δu) (hρu : 0 < ρu) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ n ≤ N, ∃ α' : ℝ, 0 < α' ∧ ShiftBounds.{u} n r α ρ α') ∧
      ∃ ρW₀ : ℝ, 0 < ρW₀ ∧ ∀ ρW : ℝ, 0 < ρW → ρW ≤ ρW₀ → ∀ n ≤ N,
        ρW ≤ centreRadius.{u} H δu ρu A' ∧ ρW ^ 2 < ρ ^ 2 ∧ ρW ^ 2 + ρ ^ 2 < δu ∧
        Real.sqrt (3 * distortion n) * (centreSpreadConst.{u} H A' * ρW) <
          min (ρ / 4) (ρu / 2) := by
  obtain ⟨ρ₀, hρ₀, hsb⟩ := ChartFlow.exists_uniform_shiftBounds.{u} N hr hα
  set ρ : ℝ := min ρ₀ (Real.sqrt (δu / 4)) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (Real.sqrt_pos.2 (by positivity))
  have hρ2 : ρ ^ 2 ≤ δu / 4 := by
    have h := pow_le_pow_left₀ hρ.le (min_le_right ρ₀ (Real.sqrt (δu / 4))) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hCs := centreSpreadConst_pos.{u} H A'
  set m : ℝ := min (ρ / 4) (ρu / 2) with hmdef
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hk : ∀ d : ℕ, 0 < Real.sqrt (3 * distortion d) * centreSpreadConst.{u} H A' := fun d =>
    mul_pos (Real.sqrt_pos.2 (by linarith [one_le_distortion d])) hCs
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨ρ, hρ, fun n hn => hsb ρ ⟨hρ, min_le_left _ _⟩ n hn,
    min (centreRadius.{u} H δu ρu A') (min (ρ / 2) ((Finset.range (N + 1)).inf' hne fun d =>
      m / (2 * (Real.sqrt (3 * distortion d) * centreSpreadConst.{u} H A')))),
    lt_min (centreRadius_pos hδu hρu) (lt_min (by positivity)
      ((Finset.lt_inf'_iff hne).2 fun d _ => div_pos hm (by linarith [hk d]))),
    fun ρW hρW hρW₀ n hn => ⟨hρW₀.trans (min_le_left _ _), ?_, ?_, ?_⟩⟩
  · have h1 : ρW ≤ ρ / 2 := hρW₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  · have h1 : ρW ≤ ρ / 2 := hρW₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  · have h1 : ρW ≤ m / (2 * (Real.sqrt (3 * distortion n) * centreSpreadConst.{u} H A')) :=
      hρW₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))))
    have hkn := hk n
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### UC-H, uniformly in the subsequence -/

namespace Bamler.MetricFlow.SmoothConvergence

open ChartFlow Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **UC-H, uniformly in the subsequence** (label C; see the module Labels). In the setting of
Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then,
besides the constants `r, α, δu, ρu, A'` of UC4
(`Witness.exists_uniform_chartRealization_massPos_dim_le`), there are a scale `ρ > 0` and a bound
`ρW₀ > 0`, all fixed before the subsequence, such that `t(x_∞) - ρ_W²` is a time of `X^∞` for
`0 < ρ_W ≤ ρW₀`, and along EVERY subsequence `σ` there is
UC4's chart realization `D` (dimension `n ≤ ⌊H/4⌋`, chart data with `hb`, `hwk`, `happ`, the chart
link, `MassPos`, `UniformShape δu ρu A'`) such that, for every limit map `Φ` of `D`, every kernel
extension `X` of `Φ` with the heat and conjugate fields:
- the image of `φ_∞ = X.toRegularChart hheat hconj` lies below a time of `I^∞`;
- for every `0 < ρ_W ≤ ρW₀`, `P^*(x_∞; ρ_W)` lies in the image of `φ_∞`, and the member triple
  `(φ_∞, D.chart ∘ Φ.d, q ↦ D.toCarrier (Φ.d k) q.down)` has the stage bounds of the contract on
  `P^*(x_∞; ρ_W)` at the scale `ρ`. -/
theorem Witness.exists_uniform_chartRealization_stageBounds (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (r : ℝ) (hr : 0 < r) (α δu ρu A' ρ ρW₀ : ℝ), 0 < α ∧ 0 < δu ∧ 0 < ρu ∧ 0 < A' ∧
      0 < ρ ∧ 0 < ρW₀ ∧
      (∀ ρW : ℝ≥0, 0 < ρW → (ρW : ℝ) ≤ ρW₀ →
        (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times) ∧
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ n : ℕ, n ≤ ⌊(H : ℝ) / 4⌋₊ ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
        ∃ (ψ : ∀ k, (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
          (yk : ∀ k, (ψ k).Carrier),
          (∀ k, (((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k)).Bounds
            r α) ∧
          (∀ k, Icc (((w.point (σ (φ₀ k))).time : ℝ) - r ^ 2)
            ((w.point (σ (φ₀ k))).time + r ^ 2) ⊆ (ψ k).openTimes) ∧
          (∀ k, ∃ ht : ((w.point (σ (φ₀ k))).time : ℝ) ∈ (ψ k).times,
            (ψ k).toSpaceTime (yk k, ⟨_, ht⟩) = w.point (σ (φ₀ k))) ∧
          ∃ (L : ChartFlowLimit
              (fun k => ((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k))
              hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)))
            (D : Realization (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J H L
              (fun k => ((w.point (σ (φ₀ k))).time : ℝ)) xInf (fun k => w.point (σ k))),
            Realization.IsChartRealization (P := fun o => P (o.map σ))
                (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k)) (φ₀ := φ₀)
                (L := L) ψ hn yk D ∧
              D.MassPos ∧ D.UniformShape δu ρu A' ∧
              ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs) (hheat : X.HeatField)
                (hconj : X.ConjugateField),
                (∀ z ∈ range (X.toRegularChart hheat hconj).toSpaceTime,
                  ∃ s ∈ I none, (z.time : ℝ) < s) ∧
                ∀ (ρW : ℝ≥0), 0 < ρW → (ρW : ℝ) ≤ ρW₀ →
                ∀ hbW : (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times,
                  (P none).flow.parabolicBall xInf ρW hbW ⊆
                      range (X.toRegularChart hheat hconj).toSpaceTime ∧
                  ∀ (p : (X.toRegularChart hheat hconj).Carrier)
                    (t : (X.toRegularChart hheat hconj).times),
                    (X.toRegularChart hheat hconj).toSpaceTime (p, t) ∈
                        (P none).flow.parabolicBall xInf ρW hbW →
                      ∃ α' : ℝ, 0 < α' ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
                        ((D.chart (Φ.d y.2)).toChartFlow (D.toCarrier (Φ.d y.2) y.1.1.down.1)
                            y.1.2).Bounds ρ α' ∧
                          Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart (Φ.d y.2)).openTimes := by
  obtain ⟨r, hr, α, δu, ρu, A', hα, hδu, hρu, hA', hD⟩ :=
    w.exists_uniform_chartRealization_massPos_dim_le hS hlt
  obtain ⟨ρ, hρ, hsb, ρW₀, hρW₀, hcond⟩ :=
    exists_uniform_stageScales.{u} (A' := A') ⌊(H : ℝ) / 4⌋₊ H hr hα hδu hρu
  -- `t(x_∞) - ρ_W²` is a time of `X^∞`: it lies in the window of the realization along `σ = id`
  have htimes : ∀ ρW : ℝ≥0, 0 < ρW → (ρW : ℝ) ≤ ρW₀ →
      (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times := by
    intro ρW hρW hle
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, D₀, _, _, hsh₀⟩ := hD id strictMono_id
    obtain ⟨-, -, h3, -⟩ := hcond (ρW : ℝ) (by exact_mod_cast hρW) hle 0 (Nat.zero_le _)
    have hpos : (0 : ℝ) < (ρW : ℝ) ^ 2 := by positivity
    have hlo := hsh₀.lo_le
    have hhi := D₀.time_mem.2
    refine D₀.times_none ⟨?_, ?_⟩
    · rw [NNReal.coe_pow]
      nlinarith
    · rw [NNReal.coe_pow]
      linarith
  refine ⟨r, hr, α, δu, ρu, A', ρ, ρW₀, hα, hδu, hρu, hA', hρ, hρW₀, htimes, fun σ hσ => ?_⟩
  obtain ⟨n, hnN, φ₀, hφ₀, ψ, hn, yk, hb, hwk, happ, L, D, hC, hmp, hsh⟩ := hD σ hσ
  refine ⟨n, hnN, φ₀, hφ₀, ψ, hn, yk, hb, hwk, happ, L, D, hC, hmp, hsh,
    fun Φ Cs X hheat hconj => ⟨?_, fun ρW hρW hle hbW => ?_⟩⟩
  · rintro _ ⟨⟨q, t⟩, rfl⟩
    obtain ⟨s', hs', hhi⟩ := D.below_top
    exact ⟨s', hs', t.2.2.trans hhi⟩
  obtain ⟨α', hα', hshift⟩ := hsb n hnN
  obtain ⟨h1, h2, h3, h4⟩ := hcond (ρW : ℝ) (by exact_mod_cast hρW) hle n hnN
  exact ⟨(X.parabolicBall_subset_range_of_uniformShape hsh hρW h1 hbW).trans
      (X.range_toSpaceTime_toRegularChart hheat hconj).ge,
    KernelExtension.stageBounds_parabolicBall_of_isChartRealization hC X hheat hconj hb hsh hα'
      hshift hρW h1 h2 h3 h4 hbW⟩

end Bamler.MetricFlow.SmoothConvergence

end
