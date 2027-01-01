/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConvergesTools
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence

/-!
# Theorem 9.21(c) for the chart `φ_∞` of Lemma 9.23: convergence within `𝔉` gives preimages

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), the paragraph
"Next, we verify Assertion (c)", first half (l.5977–5993): if `x̃_i → x̃_∞ ∈ U` within `𝔉`, then
`x̃_i ∈ ψ_i(U)` for large `i` and `ψ_i^{-1}(x̃_i) → x̃_∞`, where `ψ_i = φ_i ∘ φ_∞^{-1}`
(Theorem 9.21(c), `Thm_smooth_convergence_c`, direction ⇒). This file is checkpoint CP-c2 of
lane L7-c.

The data are a realization `D` (`Lemma923Map.Realization`), its limit maps `Φ : LimitMap D` on the
countable dense set `Q` of good times (Claim 9.23.3) and their extension
`X : KernelExtension Φ Cs` (Claim 9.23.5(a)); `φ_∞(p, w)` is `X.toSpaceTime (p, w)` and the stage
charts are `ψ_k(a, s) = (D.chart (Φ.d (κ k))).toSpaceTime (D.toCarrier (Φ.d (κ k)) a, s)`. The
statements hold along `m = D.idx ∘ Φ.d ∘ κ` for **every** strictly increasing `κ` (the hereditary
form of the field `converges_iff` of the atlas member): nothing in the proof passes to a further
subsequence, since the time-wise convergence at the times of `Q` holds along every further
subsequence of `D.idx` (`Realization.timewise`) and `LimitMap.tendsto` is a statement eventually
along `Φ.d`. The chart `X.toRegularChart hheat hconj` reads `X.toSpaceTime` through `ULift.down`
(`KernelExtension.toRegularChart_toSpaceTime`, `rfl`), so no `HeatField` or `ConjugateField` is
assumed here.

## Proof

Claims used: Claim 9.23.1 (`Cl_CHF_W1_conv`) at a time `t' ∈ Q` before `w`
(`Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`, with the standing
assumptions along `m` and time-wise set `J ∪ {t'}` from `Realization.timewise`; the retained set
`J` of the point convergence is free); Claim 9.23.3 (`LimitMap.tendsto`); Claim 9.23.5(a)
(`KernelExtension.kernel_le`); `H`-centres and their transport
(`MetricFlow.isHCenter_of_edist_le`); Proposition 9.16(b) at the chart points of the realization
(`Realization.exists_slice_eq_of_isHCenter`); the moving-stage comparison
(`Realization.exists_eventually_mem_space_of_pullback_lt`); uniqueness of chart preimages.

## Findings on the printed proof (proof repairs, not grounds for C)

* l.5981, "For `t` sufficiently close to `t(x̃_∞)` we have `x̃*_∞ ∈ U`": an `H`-centre of `x̃_∞` at
  time `t` lies in `φ_{∞,t}(M')` only if the slice image contains a ball about `φ_{∞,t}(p)` whose
  radius is uniform as `t ↗ t(x̃_∞)`, the uniformity that the printed proof of Claim 9.23.7 does
  not show (l.5894). Here no `H`-centre of `x̃_∞` is used: the chart point `φ_{∞,t'}(p)` itself is
  compared with `ν^∞_{x̃_∞; t'}` by Claim 9.23.5(a).
* l.5992, "by (9.30) and Assertion (a), which we have already established, and Proposition
  9.16(b)": Proposition 9.16(b) is applied at `x(t₁) = x̃*_i`, which needs `x̃*_i` to be the
  survival point of a regular point with an unscathed, curvature-bounded parabolic neighbourhood;
  `x̃*_i` is only known to be close to `ψ_i(x̃*_∞)` in the slice distance, and placing it in the
  stage chart needs chart balls equal to slice balls. Here the chart point `φ_{k,t'}(p)` is shown to
  be an `H'`-centre of `x̃_k`, `H' = (√H + 2|Cs| + 1 + √H)²` independent of `t'`
  (`eventually_isHCenter_slice`), and Proposition 9.16(b) is applied at that chart point with the
  realization's `room` and `curvature`, as in the repaired Claims 9.23.4(g), 9.23.5(b) and 9.23.7.
  "Assertion (a)" enters only as the moving-stage comparison of the pulled-back metrics with
  `g'_w`, taken from the local flow limit; no shrinking of `r_*` is used, only `t' ↗ w`.
* l.5993: the preimage `ψ_k^{-1}(x̃_k)` is unique, so the bounds obtained for different `t'`
  concern one point.

## Domain

The statements hold at every `p ∈ M' = D.space` and every time `w` of the window `(lo, hi)`: `M'`
is open and `room`, `curvature` hold on `closure M'`, and `Q` is dense in `(lo, w)`. No further
shrinking of `M'` or of the window is needed, and `MassPos` enters only through the existence of
`Φ`.

## Main results

* `KernelExtension.eventually_isHCenter_slice`: the chart point `φ_{k,t'}(p)` is eventually an
  `H'`-centre of `x_k`, at every `t' ∈ Q` before `w`.
* `KernelExtension.exists_tendsto_of_pointConvergesWithin`: **Theorem 9.21(c), ⇒**, for `φ_∞`.

## Labels

`KernelExtension.exists_tendsto_of_pointConvergesWithin` (Theorem 9.21(c) for `φ_∞`, ⇒) is **C** on
statement-level grounds only: the corrected domain (the open window `(lo, hi)` and
`M' = D.space`), the subsequential atlas form (along `D.idx ∘ Φ.d ∘ κ`, not along the original
sequence), and its dependence on `Φ`, which exists on `MassPos` (`Realization.exists_limitMap`).
The findings above are proof repairs, not grounds for C.
`KernelExtension.eventually_isHCenter_slice` is **P**. No `HeatField`, `ConjugateField`,
`IsSmooth`, `MassPos` or `Setting` hypothesis is used.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

namespace KernelExtension

/-- **The chart point is an `H'`-centre** (the `H`-centre step of 9.21(c), ⇒, repairing
l.5981 and l.5992): let `x_k → φ_∞(p, w)` within `𝔉` along `m = D.idx ∘ Φ.d ∘ κ`, uniformly over
`J`. There is `H' ≥ H` such that at every `t' ∈ Q` before `w` the chart point `φ_{k,t'}(p)` of
`X^{m k}` is eventually an `H'`-centre of `x_k`. The four-step chain in `Z_{t'}`
(`wassersteinOnePrimal_le_chain`) through `φ_{∞,t'}(p)` and the kernels `ν_{x_k; t'}`,
`ν^∞_{φ_∞(p,w); t'}` bounds the distance from `φ_{k,t'}(p)` to an `H`-centre of `x_k` by
`(√H + 2|Cs| + 1) √(t(x_k) - t')`, by Claim 9.23.1 at the time-wise time `t'`, Claim 9.23.3 and
Claim 9.23.5(a); then `MetricFlow.isHCenter_of_edist_le` applies. -/
theorem eventually_isHCenter_slice (X : KernelExtension Φ Cs) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (p : D.space) (w : Ioo D.lo D.hi) (x : ∀ k, (P (some (D.idx (Φ.d (κ k))))).flow.SpaceTime)
    (hx : (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).time)
      (fun o => (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).point) J) :
    ∃ H' : ℝ≥0, H ≤ H' ∧ ∀ t' (ht' : t' ∈ Φ.Q), t' < w → ∀ᶠ k in atTop,
      ∃ hk : (⟨t', D.times_some (Φ.d (κ k)) (Φ.good t' ht').1⟩ :
          (P (some (D.idx (Φ.d (κ k))))).times) ≤ (x k).time,
        (P (some (D.idx (Φ.d (κ k))))).flow.IsHCenter H'
          ⟨t', D.times_some (Φ.d (κ k)) (Φ.good t' ht').1⟩ (x k).time hk (x k).point
          (D.slice (Φ.d (κ k)) (Φ.good t' ht').1 p) := by
  classical
  have hν : StrictMono (Φ.d ∘ κ) := Φ.strictMono_d.comp hκ
  -- the constant: `y_k = φ_{k,t'}(p)` is within `b √(t_k - t')` of an `H`-centre of `x_k`
  set b : ℝ := Real.sqrt H + 2 * |Cs| + 1 with hb
  refine ⟨Real.toNNReal ((b + Real.sqrt H) ^ 2), ?_, fun t' ht' ht'w => ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg _)]
    nlinarith [Real.sq_sqrt H.coe_nonneg, Real.sqrt_nonneg (H : ℝ), abs_nonneg Cs]
  have gt' := Φ.good t' ht'
  -- ingredient 1: Claim 9.23.1 at the time-wise time `t'` along `idx ∘ d ∘ κ` (`J₀ = J` free)
  have hS := D.timewise t' ⟨(P none).subset (D.times_none gt'.1), gt'.2.1⟩ (Φ.d ∘ κ) hν
  obtain ⟨hev, hW⟩ := hS.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin hx
    (mem_union_right _ rfl) ((P none).subset (D.times_none gt'.1)) ht'w
  -- ingredient 2: the slice points of `p` at `t'` converge in `Z_{t'}` (Claim 9.23.3)
  have hZ : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ hc : t' ∈ C.times (some (D.idx (Φ.d (κ k)))),
      dist (C.embedding (some (D.idx (Φ.d (κ k)))) ⟨t', hc⟩ (D.slice (Φ.d (κ k)) gt'.1 p))
        (C.embedding none ⟨t', gt'.2.2.1⟩ (Φ.map t' ht' p)) < ε := fun ε hε => by
    filter_upwards [hκ.tendsto_atTop.eventually (Φ.tendsto t' ht' {(p : L.domain)}
      (singleton_subset_iff.2 p.2) isCompact_singleton ε hε)] with k hk hc
    exact hk hc p rfl
  -- ingredient 3: Claim 9.23.5(a) between `t'` and `w`, at `φ_{∞,t'}(p) = Φ.map t' p`
  have hker := X.kernel_le p t' gt'.1 w w.2 ht'w.le
  have hmap : X.map t' gt'.1 p = Φ.map t' ht' p := X.map_eq_apply ht' gt'.1 p
  -- ingredient 4: `H`-centres in the stage flows, and their transport (`isHCenter_of_edist_le`)
  have hHs : ∀ k, (P (some (D.idx (Φ.d (κ k))))).flow.IsHConcentrated H :=
    fun k => (D.ordConnected_leftOpen_isHConcentrated_stage_of_le le_rfl (Φ.d (κ k))).2.2.1
  -- the scales: `δ₀ = w - t'`, the errors `η`, and `t_k - t' ∈ (δ₀/2, 2δ₀)` eventually
  have hb0 : 0 ≤ b := by positivity
  have hHb : (b + Real.sqrt H) ^ 2 ≤ ((Real.toNNReal ((b + Real.sqrt H) ^ 2) : ℝ≥0) : ℝ) :=
    Real.le_coe_toNNReal _
  have hδ₀ : 0 < (w : ℝ) - t' := sub_pos.2 ht'w
  have hη : 0 < Real.sqrt (((w : ℝ) - t') / 2) / 2 := by positivity
  have htime : Tendsto (fun k => ((x k).time : ℝ)) atTop (𝓝 (w : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ J).1 hx).1
  have hwin : Ioo ((w : ℝ) - ((w : ℝ) - t') / 2) ((w : ℝ) + ((w : ℝ) - t')) ∈ 𝓝 (w : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hev, hW _ (ENNReal.ofReal_pos.2 hη), hZ _ hη, htime.eventually hwin]
    with k hk1 hk2 hk3 hk4
  obtain ⟨hlt, hc⟩ := hk1
  have hk : (⟨t', D.times_some (Φ.d (κ k)) gt'.1⟩ : (P (some (D.idx (Φ.d (κ k))))).times) ≤
      (x k).time := hlt.le
  refine ⟨hk, ?_⟩
  obtain ⟨z, hz⟩ := (P (some (D.idx (Φ.d (κ k))))).flow.exists_isHCenter (hHs k) _ _ hk
    (x k).point
  refine (P (some (D.idx (Φ.d (κ k))))).flow.isHCenter_of_edist_le hk hz hb0 ?_ hHb
  -- the four-step chain in `Z_{t'}`
  have hi := C.isometry_embedding (some (D.idx (Φ.d (κ k)))) ⟨t', hc.1⟩
  have hj := C.isometry_embedding none ⟨t', gt'.2.2.1⟩
  have hchain := wassersteinOnePrimal_le_chain
    (Measure.dirac (D.slice (Φ.d (κ k)) gt'.1 p)).toProbabilityMeasure
    ((P (some (D.idx (Φ.d (κ k))))).flow.kernelProbability _ _ hk (x k).point)
    (Measure.dirac z).toProbabilityMeasure (Measure.dirac (Φ.map t' ht' p)).toProbabilityMeasure
    ((P none).flow.kernelProbability ⟨t', D.times_none gt'.1⟩ ⟨w, D.times_none w.2⟩ ht'w.le
      (X.map w w.2 p)) hi hj
  rw [wassersteinOnePrimal_dirac_dirac_of_borel,
    wassersteinOnePrimal_map_dirac_dirac hj.continuous.measurable hi.continuous.measurable,
    wassersteinOnePrimal_comm _ (Measure.dirac z).toProbabilityMeasure] at hchain
  have h1 : edist (C.embedding none ⟨t', gt'.2.2.1⟩ (Φ.map t' ht' p))
      (C.embedding (some (D.idx (Φ.d (κ k)))) ⟨t', hc.1⟩ (D.slice (Φ.d (κ k)) gt'.1 p)) ≤
        ENNReal.ofReal (Real.sqrt (((w : ℝ) - t') / 2) / 2) := by
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (hk3 hc.1).le
  have h2 := hker
  rw [hmap] at h2
  have h3 : wassersteinOnePrimal
      (((P none).flow.kernelProbability ⟨t', D.times_none gt'.1⟩ ⟨w, D.times_none w.2⟩ ht'w.le
        (X.map w w.2 p)).map (C.embedding none ⟨t', gt'.2.2.1⟩))
      (((P (some (D.idx (Φ.d (κ k))))).flow.kernelProbability _ _ hk (x k).point).map
        (C.embedding (some (D.idx (Φ.d (κ k)))) ⟨t', hc.1⟩)) ≤
        ENNReal.ofReal (Real.sqrt (((w : ℝ) - t') / 2) / 2) := by
    rw [wassersteinOnePrimal_comm]
    exact hk2 hc hlt
  have h4 := (P (some (D.idx (Φ.d (κ k))))).flow.wassersteinOnePrimal_le_of_isHCenter _ _ hk hz
  -- the arithmetic: `2η ≤ √s`, `√δ₀ ≤ 2 √s`, `√(H s) = √H √s` for `s = t_k - t'`
  set sk : ℝ := ((x k).time : ℝ) - t'
  have hs1 : ((w : ℝ) - t') / 2 ≤ sk := by linarith [hk4.1]
  have hs2 : (w : ℝ) - t' ≤ 4 * sk := by linarith [hk4.1]
  have hq1 : 2 * (Real.sqrt (((w : ℝ) - t') / 2) / 2) ≤ Real.sqrt sk := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Real.sqrt_le_sqrt hs1
  have hq2 : Real.sqrt ((w : ℝ) - t') ≤ 2 * Real.sqrt sk := by
    calc Real.sqrt ((w : ℝ) - t') ≤ Real.sqrt (2 ^ 2 * sk) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt sk := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hq3 : Real.sqrt ((H : ℝ) * sk) = Real.sqrt H * Real.sqrt sk :=
    Real.sqrt_mul H.coe_nonneg sk
  have hCs : Cs * Real.sqrt ((w : ℝ) - t') ≤ |Cs| * (2 * Real.sqrt sk) :=
    (mul_le_mul_of_nonneg_right (le_abs_self Cs) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hq2 (abs_nonneg Cs))
  have hsum : ENNReal.ofReal (Real.sqrt (((w : ℝ) - t') / 2) / 2) +
      ENNReal.ofReal (Cs * Real.sqrt ((w : ℝ) - t')) +
      ENNReal.ofReal (Real.sqrt (((w : ℝ) - t') / 2) / 2) +
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * sk)) ≤ ENNReal.ofReal (b * Real.sqrt sk) := by
    refine (add_le_add (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hCs)) le_rfl)
      le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hq3]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hb]
    nlinarith [Real.sqrt_nonneg sk, abs_nonneg Cs, Real.sqrt_nonneg (H : ℝ)]
  exact hchain.trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans hsum)

/-- **Theorem 9.21(c), ⇒, for the chart `φ_∞` of Lemma 9.23** (TeX l.5977–5993): if
`x_k → φ_∞(p, w)` within `𝔉` along `m = D.idx ∘ Φ.d ∘ κ`, uniformly over `J`, then eventually
`x_k = ψ_k(q_k)` with `q_k ∈ M' × (lo, hi)`, and `q_k → (p, w)`. The preimages are unique
(`Realization.eq_of_toSpaceTime_toCarrier_eq`); at a time `t' ∈ Q` before `w` the chart point of
`p` is an `H'`-centre of `x_k` (`eventually_isHCenter_slice`), so Proposition 9.16(b) at that chart
point (`Realization.exists_slice_eq_of_isHCenter`) gives a preimage at pulled-back distance
`≤ C' √(t(x_k) - t')` from `p`, which lies in `M'` at `g'_w`-distance at most twice that
(`Realization.exists_eventually_mem_space_of_pullback_lt`); `t' ↗ w` gives the convergence.
**C** (statement-level grounds only; see the module docstring). -/
theorem exists_tendsto_of_pointConvergesWithin (X : KernelExtension Φ Cs) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (p : D.space) (w : Ioo D.lo D.hi)
    (x : ∀ k, (P (some (D.idx (Φ.d (κ k))))).flow.SpaceTime)
    (hx : (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).time)
      (fun o => (extend (P := fun o => P (o.map (D.idx ∘ Φ.d ∘ κ)))
        (X.toSpaceTime (p, w)) x o).point) J) :
    ∃ q : ℕ → D.space × ℝ,
      (∀ᶠ k in atTop, ∃ h : (q k).2 ∈ (D.chart (Φ.d (κ k))).times, (q k).2 ∈ Ioo D.lo D.hi ∧
        (D.chart (Φ.d (κ k))).toSpaceTime (D.toCarrier (Φ.d (κ k)) (q k).1, ⟨(q k).2, h⟩) = x k) ∧
      Tendsto q atTop (𝓝 (p, (w : ℝ))) := by
  classical
  have hν : StrictMono (Φ.d ∘ κ) := Φ.strictMono_d.comp hκ
  have hw := w.2
  have htime : Tendsto (fun k => ((x k).time : ℝ)) atTop (𝓝 (w : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ J).1 hx).1
  -- candidate preimages, and their uniqueness
  let good : ℕ → D.space × ℝ → Prop := fun k z =>
    ∃ h : z.2 ∈ (D.chart (Φ.d (κ k))).times, z.2 ∈ Ioo D.lo D.hi ∧
      (D.chart (Φ.d (κ k))).toSpaceTime (D.toCarrier (Φ.d (κ k)) z.1, ⟨z.2, h⟩) = x k
  have huniq : ∀ k z z', good k z → good k z' → z = z' := by
    rintro k z z' ⟨h, -, he⟩ ⟨h', -, he'⟩
    obtain ⟨h1, h2⟩ := D.eq_of_toSpaceTime_toCarrier_eq (Φ.d (κ k)) h h' (he.trans he'.symm)
    exact Prod.ext (Subtype.ext h1) h2
  let q : ℕ → D.space × ℝ := fun k => if h : ∃ z, good k z then h.choose else (p, (w : ℝ))
  have hqgood : ∀ k z, good k z → q k = z := by
    intro k z hz
    have hex : ∃ z, good k z := ⟨z, hz⟩
    change (if h : ∃ z, good k z then h.choose else (p, (w : ℝ))) = z
    split_ifs
    exact huniq k _ _ (Exists.choose_spec _) hz
  -- the main estimate: eventually a preimage in any neighbourhood of `(p, w)`
  have hmain : ∀ U ∈ 𝓝 (p, (w : ℝ)), ∀ᶠ k in atTop, ∃ z ∈ U, good k z := by
    intro U hU
    obtain ⟨ε, hε, hbox⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z : D.space × ℝ,
        riemannianEDistOf (D.limitMetric w) (p : L.domain) (z.1 : L.domain) <
          ENNReal.ofReal ε → |z.2 - w| < ε → z ∈ U := by
      rw [nhds_prod_eq] at hU
      obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_prod_iff.1 hU
      obtain ⟨U', hU', hU'U⟩ := (mem_nhds_subtype D.space p U₁).1 hU₁
      obtain ⟨r', hr', hrU⟩ :=
        exists_pos_riemannianClosedBallOf_subset_of_mem_nhds (D.limitMetric w) (p : L.domain) hU'
      obtain ⟨ε', hε', hV'⟩ := Metric.mem_nhds_iff.1 hU₂
      refine ⟨min r' ε', lt_min hr' hε', fun z hz1 hz2 => hUU ⟨hU'U (hrU ?_), hV' ?_⟩⟩
      · change riemannianEDistOf (D.limitMetric w) (p : L.domain) z.1 ≤ ENNReal.ofReal r'
        exact hz1.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      · rw [Metric.mem_ball, Real.dist_eq]
        exact hz2.trans_le (min_le_right _ _)
    obtain ⟨H', hHH', hcen⟩ := X.eventually_isHCenter_slice hκ p w x hx
    obtain ⟨c', C', hc', hC', hstage⟩ := D.exists_slice_eq_of_isHCenter hHH'
    obtain ⟨R₀, hR₀, hcmp⟩ :=
      D.exists_eventually_mem_space_of_pullback_lt hν.tendsto_atTop hw htime p.2
    -- a time `t' ∈ Q` just before `w`
    set δ : ℝ := min (c' * D.ρ₀ ^ 2 / 2) (min ((R₀ / (4 * C')) ^ 2 / 2)
      (min ((ε / (4 * C')) ^ 2 / 2) ε))
    have hδ : 0 < δ := lt_min (by have := D.ρ₀_pos; positivity) (lt_min (by positivity)
      (lt_min (by positivity) hε))
    have hδ1 : δ ≤ c' * D.ρ₀ ^ 2 / 2 := min_le_left _ _
    have hδ2 : δ ≤ (R₀ / (4 * C')) ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ (ε / (4 * C')) ^ 2 / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ4 : δ ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨t', ht'Q, ht'lo, ht'w, ht'δ⟩ : ∃ t' ∈ Φ.Q, D.lo < t' ∧ t' < w ∧ (w : ℝ) - t' < δ := by
      have hc1 : max D.lo ((w : ℝ) - δ) < w := max_lt hw.1 (by linarith)
      have hmid : (max D.lo ((w : ℝ) - δ) + w) / 2 ∈ Ioo D.lo D.hi :=
        ⟨by linarith [le_max_left D.lo ((w : ℝ) - δ)], by linarith [hw.2]⟩
      obtain ⟨T, hT1, hT2⟩ := mem_closure_iff.1 (Φ.dense hmid)
        (Ioo (max D.lo ((w : ℝ) - δ)) w) isOpen_Ioo ⟨by linarith, by linarith⟩
      exact ⟨T, hT2, (le_max_left _ _).trans_lt hT1.1, hT1.2,
        by linarith [le_max_right D.lo ((w : ℝ) - δ), hT1.1]⟩
    have gt' := Φ.good t' ht'Q
    have hwin : Ioo t' (min D.hi (min ((w : ℝ) + δ) ((w : ℝ) + ε))) ∈ 𝓝 (w : ℝ) :=
      Ioo_mem_nhds ht'w (lt_min hw.2 (lt_min (by linarith) (by linarith)))
    filter_upwards [hcen t' ht'Q ht'w, htime.eventually hwin, hcmp] with k hk1 hk2 hk3
    obtain ⟨hk, hH⟩ := hk1
    set t₂ : ℝ := ((x k).time : ℝ)
    have hm1 := min_le_left D.hi (min ((w : ℝ) + δ) ((w : ℝ) + ε))
    have hm2 := (min_le_right D.hi (min ((w : ℝ) + δ) ((w : ℝ) + ε))).trans (min_le_left _ _)
    have hm3 := (min_le_right D.hi (min ((w : ℝ) + δ) ((w : ℝ) + ε))).trans (min_le_right _ _)
    have h₂ : t₂ ∈ Ioo D.lo D.hi := ⟨ht'lo.trans hk2.1, hk2.2.trans_le hm1⟩
    have h12 : t' ≤ t₂ := hk2.1.le
    have hT : t₂ - t' ≤ c' * D.ρ₀ ^ 2 := by linarith [hk2.2.trans_le hm2]
    obtain ⟨q', hq'1, hq'2⟩ := hstage (Φ.d (κ k)) (p : L.domain) (subset_closure p.2) t' gt'.1 t₂
      h₂ h12 hT (x k).point hH
    -- the distance bounds
    have hsq : Real.sqrt (t₂ - t') ≤ Real.sqrt (2 * δ) :=
      Real.sqrt_le_sqrt (by linarith [hk2.2.trans_le hm2])
    have hsqR : C' * Real.sqrt (2 * δ) ≤ R₀ / 4 := by
      have h' : Real.sqrt (2 * δ) ≤ R₀ / (4 * C') := by
        rw [Real.sqrt_le_left (by positivity)]
        linarith
      calc C' * Real.sqrt (2 * δ) ≤ C' * (R₀ / (4 * C')) := by gcongr
        _ = R₀ / 4 := by field_simp
    have hsqε : C' * Real.sqrt (2 * δ) ≤ ε / 4 := by
      have h' : Real.sqrt (2 * δ) ≤ ε / (4 * C') := by
        rw [Real.sqrt_le_left (by positivity)]
        linarith
      calc C' * Real.sqrt (2 * δ) ≤ C' * (ε / (4 * C')) := by gcongr
        _ = ε / 4 := by field_simp
    have hpb : riemannianEDistOf (L.pullback (Φ.d (κ k)) (t₂ - τ (L.sub (Φ.d (κ k)))))
        (p : L.domain) q' ≤ ENNReal.ofReal (C' * Real.sqrt (2 * δ)) :=
      hq'2.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    obtain ⟨hq'sp, hq'd⟩ := hk3 q' (hpb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR₀).2
      (by linarith)))
    refine ⟨(⟨q', hq'sp⟩, t₂), hbox _ ?_ ?_, ?_⟩
    · have h2pb : 2 * riemannianEDistOf (L.pullback (Φ.d (κ k)) (t₂ - τ (L.sub (Φ.d (κ k)))))
          (p : L.domain) q' ≤ 2 * ENNReal.ofReal (C' * Real.sqrt (2 * δ)) := by gcongr
      refine hq'd.trans_lt (h2pb.trans_lt ?_)
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    · rw [abs_lt]
      constructor <;> linarith [hk2.1, hk2.2.trans_le hm3, ht'δ]
    · refine ⟨(D.window_openTimes (Φ.d (κ k)) (Ioo_subset_Icc_self h₂)).1, h₂, ?_⟩
      change MetricFlow.SpaceTime.mk _ (D.slice (Φ.d (κ k)) h₂ q') = x k
      rw [hq'1]
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [hmain univ univ_mem] with k hk
    obtain ⟨z, -, hz⟩ := hk
    rw [hqgood k z hz]
    exact hz
  · rw [tendsto_def]
    intro U hU
    filter_upwards [hmain U hU] with k hk
    obtain ⟨z, hzU, hz⟩ := hk
    rw [mem_preimage, hqgood k z hz]
    exact hzU

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
