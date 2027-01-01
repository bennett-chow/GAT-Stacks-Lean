/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitMovingStage

/-!
# Theorem 9.21(c) for the chart `φ_∞` of Lemma 9.23: stage tools

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), the paragraph
"Next, we verify Assertion (c)" (l.5975–6011): Theorem 9.21(c) (`Thm_smooth_convergence_c`) for
the maps `ψ_i = φ_i ∘ φ_∞^{-1}`, that is, `x_i → x_∞` within `𝔉` if and only if `x_i ∈ ψ_i(U)`
for large `i` and `ψ_i^{-1}(x_i) → x_∞`. This file is checkpoint CP-c1 of lane L7-c: the
estimates in the flows `X^{idx k}` of a realization and the reindexing transports that both
directions use (`Lemma923ChartConvergesForward`, `Lemma923ChartConvergesBackward`).

The data are a realization `D` (`Lemma923Map.Realization`), its limit maps `Φ : LimitMap D` on the
countable dense set `Q` of good times (Claim 9.23.3) and, in the direction lemmas, an extension
`X : KernelExtension Φ Cs` (Claim 9.23.5(a)). In the paper's notation `ψ_k(a, s)` is the stage
chart point `(D.chart k).toSpaceTime (D.toCarrier k a, s)`, for `a ∈ M' = D.space` and a window
time `s`.

## Main results

* `MetricFlowPair.ConvergesWithinOnCompacts.reindex_reindex`: pair convergence along `m ∘ g` read
  as convergence of the tail `g` of the family reindexed along `m`.
* `MetricFlow.Correspondence.ConjugateFlowConvergesWithin.of_reindex_map_id`: conjugate-flow
  convergence along `Option.map id` is convergence of the family itself.
* `Realization.ordConnected_leftOpen_isHConcentrated_stage_of_le`: the stage flows satisfy the
  hypotheses of Proposition 9.16 with any concentration constant `H' ≥ H`.
* `Realization.eq_of_toSpaceTime_toCarrier_eq`: the stage chart points `ψ_k(a, s)` determine
  `(a, s)` (chart preimages are unique).
* `Realization.exists_slice_eq_of_isHCenter`: **Proposition 9.16(b) at the chart points of a
  realization**, with the lift by `room`: if the chart point `φ_{k,t₁}(p)` is an `H'`-centre of
  `y ∈ X^{idx k}_{t₂}`, then `y = φ_{k,t₂}(q)` with `d_{φ_k^* g_{t₂}}(p, q) ≤ C' √(t₂ - t₁)`
  (the step "Proposition 9.16(b)" at l.5992).
* `Realization.exists_eventually_mem_space_of_pullback_lt`: **the moving-stage comparison**, the
  form of "Assertion (a), which we have already established" (l.5992) that the proof of (c) uses:
  for stages `ν k → ∞` and times `ts k → w`, small pulled-back distances from `p ∈ M'` put the
  point in `M'` and bound its `g'_w`-distance.
* `LimitMap.tendsto_point_of_tendsto`: Claim 9.23.3 at moving points `p_n → p` (l.5998).

## Labels

All results of this file are **P**: they are stated for the existing data `D`, `Φ`, with the
hypotheses they use, and add no hypothesis. The labels of Theorem 9.21(c) itself are recorded in
`Lemma923ChartConvergesForward` and `Lemma923ChartConvergesBackward`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlowPair

variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Pair convergence along a composite as the tail of a reindexed family**: convergence on
compact time-intervals along `m ∘ g` (the form of `Realization.timewise` along `ν ∘ g`) is
convergence of the family `fun o => P (o.map m)` reindexed along `g`, within
`(C.reindex (Option.map m)).reindex (Option.map g)`. -/
theorem ConvergesWithinOnCompacts.reindex_reindex {m g : ℕ → ℕ} {L : Set ℝ}
    (h : ConvergesWithinOnCompacts (fun o => P (o.map (m ∘ g)))
      (C.reindex (Option.map (m ∘ g))) L) :
    ConvergesWithinOnCompacts (fun o => P ((o.map g).map m))
      ((C.reindex (Option.map m)).reindex (Option.map g)) L := by
  have key : ∀ f f' : Option ℕ → Option ℕ, f = f' →
      ConvergesWithinOnCompacts (fun o => P (f o)) (C.reindex f) L →
        ConvergesWithinOnCompacts (fun o => P (f' o)) (C.reindex f') L := by
    rintro f f' rfl hf
    exact hf
  exact key (Option.map (m ∘ g)) (fun o => (o.map g).map m)
    (funext fun o => (Option.map_map m g o).symm) h

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Conjugate-flow convergence along `Option.map id`** (the output of
`ConjugateFlowConvergesWithin.of_reindex_add` with `κ = id`) is convergence of the family itself,
on any time window. -/
theorem ConjugateFlowConvergesWithin.of_reindex_map_id {C : Correspondence.{u, v} F A}
    {B : Set ℝ} (hB : B ⊆ A) {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}
    (h : ((C.reindex (Option.map id)).restrictTime hB).ConjugateFlowConvergesWithin
      (fun o => S (o.map id)) (fun _ => hS _) (fun o => μ (o.map id)) J) :
    (C.restrictTime hB).ConjugateFlowConvergesWithin S hS μ J := by
  generalize hf : Option.map (id : ℕ → ℕ) = f at h
  have hf' : f = id := by
    rw [← hf]
    exact Option.map_id
  subst hf'
  exact h

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

variable (D : Realization P C J H L τ xInf xs)

/-- **The stage flows satisfy the hypotheses of Proposition 9.16 for `H' ≥ H`**: the time domain
of `X^{idx k}` is an interval, left-open, and `X^{idx k}` is `H'`-concentrated and almost always
intrinsic (the standing assumptions along `idx`, field `timewise` at a good time). -/
theorem ordConnected_leftOpen_isHConcentrated_stage_of_le {H' : ℝ≥0} (hHH' : H ≤ H') (k : ℕ) :
    (P (some (D.idx k))).times.OrdConnected ∧
      (∀ t ∈ (P (some (D.idx k))).times, ∃ s ∈ (P (some (D.idx k))).times, s < t) ∧
      (P (some (D.idx k))).flow.IsHConcentrated H' ∧
      (P (some (D.idx k))).flow.IsAlmostAlwaysIntrinsic := by
  obtain ⟨w₀, hw₀⟩ := D.exists_isGoodTime
  have hS := D.timewise w₀ ⟨(P none).subset (D.times_none hw₀.1), hw₀.2.1⟩ id strictMono_id
  have heq : (P (some (D.idx k))).times = I (some (D.idx k)) :=
    (P _).subset.antisymm (hS.fullyDefined (some k))
  refine ⟨hS.ordConnected_times (some k), fun t ht => ?_,
    (hS.hConcentrated (some k)).mono hHH', hS.almostAlwaysIntrinsic k⟩
  rw [heq] at ht ⊢
  exact hS.leftOpen (some k) t ht

/-- **Chart preimages are unique**: the stage chart point `ψ_k(a, s)` determines `a` and `s`
(the chart is an open embedding and `toCarrier k` is injective). -/
theorem eq_of_toSpaceTime_toCarrier_eq (k : ℕ) {a a' : L.domain} {s₁ s₂ : ℝ}
    (h₁ : s₁ ∈ (D.chart k).times) (h₂ : s₂ ∈ (D.chart k).times)
    (he : (D.chart k).toSpaceTime (D.toCarrier k a, ⟨s₁, h₁⟩) =
      (D.chart k).toSpaceTime (D.toCarrier k a', ⟨s₂, h₂⟩)) : a = a' ∧ s₁ = s₂ := by
  have hpr := (D.chart k).isOpenEmbedding_toSpaceTime.injective he
  exact ⟨D.injective_toCarrier k (congrArg Prod.fst hpr),
    congrArg Subtype.val (congrArg Prod.snd hpr)⟩

/-- **Proposition 9.16(b) at the chart points of a realization, with the lift by `room`** (the
step "Proposition 9.16(b)" of l.5992, at the chart point instead of an `H`-centre): for `H' ≥ H`
there are `c', C' > 0` such that for every `k`, all `t₁ ≤ t₂` in the window with
`t₂ - t₁ ≤ c' ρ₀²` and `p ∈ closure M'`, every `y ∈ X^{idx k}_{t₂}` of which the chart point
`φ_{k,t₁}(p)` is an `H'`-centre is a chart point `φ_{k,t₂}(q)` of the limit domain, with
`d_{φ_k^* g_{t₂}}(p, q) ≤ C' √(t₂ - t₁)`. The chart form of Proposition 9.16(b)
(`RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated`) is applied at
radius `ρ₀` with the fields `room` and `curvature`, and `room` lifts the chart point. -/
theorem exists_slice_eq_of_isHCenter {H' : ℝ≥0} (hHH' : H ≤ H') :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ k, ∀ p ∈ closure D.space, ∀ t₁ (h₁ : t₁ ∈ Ioo D.lo D.hi)
      t₂ (h₂ : t₂ ∈ Ioo D.lo D.hi) (h : t₁ ≤ t₂), t₂ - t₁ ≤ c' * D.ρ₀ ^ 2 →
      ∀ y : (P (some (D.idx k))).flow.Slice ⟨t₂, D.times_some k h₂⟩,
        (P (some (D.idx k))).flow.IsHCenter H' ⟨t₁, D.times_some k h₁⟩
          ⟨t₂, D.times_some k h₂⟩ h y (D.slice k h₁ p) →
        ∃ q : L.domain, D.slice k h₂ q = y ∧
          riemannianEDistOf (L.pullback k (t₂ - τ (L.sub k))) p q ≤
            ENNReal.ofReal (C' * Real.sqrt (t₂ - t₁)) := by
  obtain ⟨c', C', hc', hC', hb⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H'
  refine ⟨c', C', hc', hC', fun k p hp t₁ h₁ t₂ h₂ h hT y hy => ?_⟩
  obtain ⟨hord, hleft, hH, hai⟩ := D.ordConnected_leftOpen_isHConcentrated_stage_of_le hHH' k
  have ht₁ : t₁ ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self h₁)).1
  have ht₂ : t₂ ∈ (D.chart k).times := (D.window_openTimes k (Ioo_subset_Icc_self h₂)).1
  obtain ⟨hcpt, hlift⟩ := D.room k t₂ h₂ p hp
  obtain ⟨z, hz, hz1, hz2, -⟩ := hb (P (some (D.idx k))).flow hord hleft hH hai (D.chart k)
    (D.toCarrier k p) ⟨t₁, D.times_some k h₁⟩ ⟨t₂, D.times_some k h₂⟩ ht₁ ht₂ h
    (D.window_openTimes k (Ioo_subset_Icc_self h₁)) D.ρ₀_pos hT hcpt
    (fun z hz => D.curvature k p hp t₁ h₁ t₂ h₂ h z hz) y hy
  obtain ⟨q, hq, hdq⟩ := hlift z (hz1.trans ((ENNReal.ofReal_lt_ofReal_iff D.ρ₀_pos).2
    (by nlinarith [D.ρ₀_pos])))
  refine ⟨q, ?_, ?_⟩
  · change (D.chart k).slice ⟨t₂, _⟩ (D.toCarrier k q) = y
    rw [hq]
    exact hz
  · rw [hdq]
    exact hz2

/-- **The moving-stage comparison** (the content of "Assertion (a), which we have already
established", l.5992, in the form the proof of (c) uses): for `p ∈ M'`, stages `ν k → ∞` and
times `ts k → w` of the window, there is `R₀ > 0` such that eventually every `q` with
`d_{φ_{ν k}^* g_{ts k}}(p, q) < R₀` lies in `M'`, with `d_{g'_w}(p, q)` at most twice the
pulled-back distance. The pulled-back metrics at the re-centred stages `ts k - τ(L.sub (ν k))`
converge to `g'_w` on a compact `g'_w`-ball about `p` inside `M'`
(`LocalFlowLimit.eventually_quadratic_bounds_pullback`), and paths leaving the ball are long
(`riemannianEDistOf_le_of_metric_lower_on_ball`). -/
theorem exists_eventually_mem_space_of_pullback_lt {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    {ts : ℕ → ℝ} {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hts : Tendsto ts atTop (𝓝 w))
    {p : L.domain} (hp : p ∈ D.space) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ᶠ k in atTop, ∀ q : L.domain,
      riemannianEDistOf (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q < ENNReal.ofReal R₀ →
        q ∈ D.space ∧ riemannianEDistOf (D.limitMetric w) p q ≤
          2 * riemannianEDistOf (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q := by
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨r₁, hr₁, hr₁c, hr₁s⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    (D.limitMetric w) p (D.isOpen_space.mem_nhds hp)
  refine ⟨1 / 2 * r₁, by positivity, ?_⟩
  have hσ : Tendsto (fun k => (ts k - τ (L.sub (ν k)), ν k)) atTop
      (𝓝 (w - (xInf.time : ℝ)) ×ˢ atTop) :=
    (hts.sub (D.tendsto_base_time.comp hν)).prodMk hν
  filter_upwards [hσ.eventually (L.eventually_quadratic_bounds_pullback (D.sub_time_mem_Ioo hw)
    hr₁c (ε := 3 / 4) (by norm_num))] with k hk q hq
  have hle := riemannianEDistOf_le_of_metric_lower_on_ball (D.limitMetric w)
    (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q (c := 1 / 2) (R := r₁) (by norm_num)
    (fun z hz v => by
      have h' := (hk z hz v).1
      have h34 : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
      rw [h34] at h'
      exact h') hq
  have hfin : riemannianEDistOf (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q ≠ ⊤ :=
    ne_top_of_lt hq
  have h2 : ENNReal.ofReal
      ((riemannianEDistOf (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q).toReal / (1 / 2)) =
      2 * riemannianEDistOf (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q := by
    rw [div_eq_mul_inv, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num, mul_comm,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin, ENNReal.ofReal_ofNat]
  rw [h2] at hle
  refine ⟨hr₁s ?_, hle⟩
  change riemannianEDistOf (D.limitMetric w) p q ≤ ENNReal.ofReal r₁
  refine hle.trans ?_
  have hq2 : 2 * riemannianEDistOf (L.pullback (ν k) (ts k - τ (L.sub (ν k)))) p q ≤
      2 * ENNReal.ofReal (1 / 2 * r₁) := by gcongr
  refine hq2.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end Realization

variable {D : Realization P C J H L τ xInf xs}

/-- **Claim 9.23.3 at moving points** (the strict convergence at `t₂` used at l.5998): at
`w ∈ Q`, if `p_n → p` in `M'`, then along any `ρ → ∞` at whose flows `w` is embedded the embedded
slice points `φ^{n}_w(φ_{n,w}(p_n))` converge to `φ^∞_w(φ_{∞,w}(p))` in `Z_w`: the limit maps
converge uniformly on a compact neighbourhood of `p` in `M'` (`LimitMap.tendsto`) and `φ_{∞,w}` is
continuous (`LimitMap.isEmbedding`). -/
theorem LimitMap.tendsto_point_of_tendsto (Φ : LimitMap D) {w : ℝ} (hw : w ∈ Φ.Q)
    {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ρ n))))) {p : D.space} {ps : ℕ → D.space}
    (hps : Tendsto ps atTop (𝓝 p)) :
    Tendsto (fun n => C.embedding (some (D.idx (Φ.d (ρ n)))) ⟨w, hc n⟩
        (D.slice (Φ.d (ρ n)) (Φ.good w hw).1 (ps n))) atTop
      (𝓝 (C.embedding none ⟨w, (Φ.good w hw).2.2.1⟩ (Φ.map w hw p))) := by
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨K, hK, hpK, hKs⟩ := exists_compact_subset D.isOpen_space p.2
  have hps' : Tendsto (fun n => (ps n : L.domain)) atTop (𝓝 (p : L.domain)) :=
    (continuous_subtype_val.tendsto _).comp hps
  have hcont : Continuous (fun q : D.space =>
      C.embedding none ⟨w, (Φ.good w hw).2.2.1⟩ (Φ.map w hw q)) :=
    (C.continuous_embedding none _).comp (Φ.isEmbedding w hw).continuous
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hρ.eventually (Φ.tendsto w hw K hKs hK (ε / 2) (half_pos hε)),
    hps'.eventually (interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1 hpK)),
    Metric.tendsto_nhds.1 ((hcont.tendsto p).comp hps) (ε / 2) (half_pos hε)] with n h₁ h₂ h₃
  have hmem : (ps n : L.domain) ∈ K := interior_subset h₂
  calc _ ≤ _ := dist_triangle _
        (C.embedding none ⟨w, (Φ.good w hw).2.2.1⟩ (Φ.map w hw (ps n))) _
    _ < ε / 2 + ε / 2 := add_lt_add (h₁ (hc n) (ps n) hmem) h₃
    _ = ε := add_halves ε

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
