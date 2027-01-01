/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceLocalLimit
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitRestrict
import DifferentialGeometry.Geometry.Metric.LocalPullDistance

/-!
# The realization of a local flow limit in the flows of Section 9.4

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5476–5627).
The proof fixes time-preserving embeddings `φ_i : M' × I' → R^i` (an exponential chart flowed
along `∂_t`), passes to a subsequence along which the convergence of the pairs is time-wise off a
null set `E_∞` (Lemma 6.3) and the pulled-back metrics converge to a Ricci flow `g'` on
`M' × I'` (Hamilton), and then works at the times `t ∈ I' \ (E_∞ ∪ E')`, `E'` the times at which
some flow is not intrinsic (Claim 9.23.3), and on a countable dense set `Q` of such times
(l.5627; Claims 9.23.4 and 9.23.5).

This file is the infrastructure of that construction (checkpoint CP-1a of the plan for the limit
map `φ_∞`): the data of the embeddings and of the subsequence, the good times, and the countable
dense set `Q`. It does not construct the data from Definition 9.20 (CP-1b) and proves none of the
claims.

## Main definitions

- `SmoothConvergence.ChartFlow.uncast`: the identification of the carrier of
  `ChartFlow.castDim h c` with that of `c`.
- `Lemma923Map.Realization P C J H L τ xInf xs`: the maps `φ_k` of the proof, for the local flow
  limit `L` of the flows shifted by the base times `τ`, on the shrunken product domain
  `space × (lo, hi)` below `sup I^∞`, along the subsequence `idx`, with the null set `E` off
  which the convergence along every further subsequence is time-wise, and the uniform geometric
  bounds (`dist_le`, `room`, `curvature`) that Claims 9.23.3–9.23.5 use.
- `Realization.slice`: the slice maps `φ_{k,w} : M' → X^{idx k}_w`.
- `Realization.limitMetric`: the limit metric `g'_w`.
- `Realization.IsGoodTime`: `w ∈ (lo, hi) \ (E ∪ E')`, embedded for the limit.
- `Realization.restrict`: the realization along a further subsequence.

## Main results

- `SmoothConvergence.Setting.comp_strictMono`: the standing assumptions of Section 9.4 pass to
  subsequences, with the same time-wise set.
- `SmoothConvergence.Setting.exists_timewise`: along any subsequence `φ` there are a further
  subsequence `κ` and a null set `E` such that, for every `t₀ ∈ I^∞ \ E` and every further
  subsequence `ρ`, the standing assumptions hold along `φ ∘ κ ∘ ρ` with time-wise set `J ∪ {t₀}`
  (the data `E`, `timewise` of a realization).
- `Realization.tendsto_base_time`, `Realization.sub_time_mem_Icc`: the base times converge to
  `t(x_∞)`, so the limit metric `g'_w` is a time of the limit flow.
- `Realization.mem_times_none`: times of the window off `E` are embedded for the limit.
- `Realization.volume_not_isGoodTime`: the good times are co-null in the window (Lemma 6.3,
  Definition 8.1 for `X^i`, and Theorem 8.3 for `X^∞`).
- `Realization.exists_countable_dense_isGoodTime`: the countable dense set `Q` of good times
  (l.5627).
- `Lemma923Map.riemannianEDistOf_domainMap_le`, `Lemma923Map.domainMap_center`: for the local flow
  limit of chart flows on their base balls (`exists_localFlowLimit_of_chartFlows`), chart
  distances are at most pulled-back distances, and the centre goes to the base point (the fields
  `dist_le` and `base` of a realization built from chart data, before the transport along
  `castDim`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

namespace ChartFlow

variable {d n : ℕ}

/-- **Chart points along `ChartFlow.castDim`**: the carrier of `c.castDim h` is that of `c`. -/
def uncast (h : d = n) (c : ChartFlow.{u} d) : (c.castDim h).Carrier → c.Carrier := by
  subst h
  exact id

/-- The transport along `castDim` preserves the distances of the metrics. -/
theorem riemannianEDistOf_uncast (h : d = n) (c : ChartFlow.{u} d) (w : ℝ)
    (a b : (c.castDim h).Carrier) :
    riemannianEDistOf (I := 𝓡 d) (c.metric w) (c.uncast h a) (c.uncast h b) =
      riemannianEDistOf (I := 𝓡 n) ((c.castDim h).metric w) a b := by
  subst h
  rfl

/-- The transport along `castDim` preserves the curvature norms of the metrics. -/
theorem curvDerivNorm_uncast (h : d = n) (c : ChartFlow.{u} d) (m : ℕ) (w : ℝ)
    (a : (c.castDim h).Carrier) :
    curvDerivNorm m (c.metric w) (c.uncast h a) = curvDerivNorm m ((c.castDim h).metric w) a := by
  subst h
  rfl

/-- The transport along `castDim` sends the base point to the base point. -/
theorem uncast_point (h : d = n) (c : ChartFlow.{u} d) :
    c.uncast h (c.castDim h).point = c.point := by
  subst h
  rfl

/-- The transport along `castDim` is injective. -/
theorem injective_uncast (h : d = n) (c : ChartFlow.{u} d) : Function.Injective (c.uncast h) := by
  subst h
  exact fun _ _ hab => hab

/-- The transport along `castDim` is surjective. -/
theorem surjective_uncast (h : d = n) (c : ChartFlow.{u} d) :
    Function.Surjective (c.uncast h) := by
  subst h
  exact fun a => ⟨a, rfl⟩

end ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- **The standing assumptions of Section 9.4 pass to subsequences**, in the reindexed
correspondence, with the same time-wise set (`ConvergesWithinOnCompacts.comp_strictMono`). -/
theorem Setting.comp_strictMono (hS : Setting P C J H) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    Setting (fun o => P (o.map κ)) (C.reindex (Option.map κ)) J H where
  ordConnected _ := hS.ordConnected _
  fullyDefined _ := hS.fullyDefined _
  almostAlwaysIntrinsic n := hS.almostAlwaysIntrinsic (κ n)
  hConcentrated _ := hS.hConcentrated _
  leftOpen _ := hS.leftOpen _
  ambient := hS.ambient
  converges := hS.converges.comp_strictMono hκ
  terminal tm htm := ⟨(hS.terminal tm htm).1, fun _ h => (hS.terminal tm htm).2 _ h⟩

/-- The standing assumptions depend on the reindexing map only through its values. -/
private theorem Setting.reindex_congr {f g : Option ℕ → Option ℕ} (hfg : f = g)
    (hS : Setting (fun o => P (f o)) (C.reindex f) J H) :
    Setting (fun o => P (g o)) (C.reindex g) J H := by
  subst hfg
  exact hS

/-- Two successive reindexings along subsequences are one reindexing along the composite. -/
private theorem Setting.reindex_comp {κ κ' : ℕ → ℕ}
    (hS : Setting (fun o => P ((o.map κ').map κ))
      ((C.reindex (Option.map κ)).reindex (Option.map κ')) J H) :
    Setting (fun o => P (o.map (κ ∘ κ'))) (C.reindex (Option.map (κ ∘ κ'))) J H :=
  Setting.reindex_congr (Option.map_comp_map κ' κ) hS

/-- **The time-wise subsequence of the proof of Lemma 9.23, along a given subsequence** (journal
Lemma 6.3 through `Setting.exists_subsequence`): in the setting of Section 9.4, along any
subsequence `φ` there are a further subsequence `κ` and a null set `E` such that, at every
`t₀ ∈ I^∞ \ E` and along every further subsequence `ρ`, the standing assumptions hold along
`φ ∘ κ ∘ ρ` with time-wise set `J ∪ {t₀}`. -/
theorem Setting.exists_timewise (hS : Setting P C J H) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : Set ℝ, volume E = 0 ∧ ∀ t₀ ∈ I none \ E,
      ∀ ρ : ℕ → ℕ, StrictMono ρ →
        Setting (fun o => P (o.map (φ ∘ κ ∘ ρ))) (C.reindex (Option.map (φ ∘ κ ∘ ρ)))
          (J ∪ {t₀}) H := by
  obtain ⟨κ, hκ, E, hE, h⟩ := (hS.comp_strictMono hφ).exists_subsequence
  refine ⟨κ, hκ, E, hE, fun t₀ ht₀ ρ hρ => ?_⟩
  have h₁ : Setting (fun o => P (o.map (φ ∘ κ))) (C.reindex (Option.map (φ ∘ κ))) (J ∪ {t₀}) H :=
    Setting.reindex_comp (h t₀ ht₀)
  exact Setting.reindex_comp (κ := φ ∘ κ) (h₁.comp_strictMono hρ)

/-- **The window of the proof of Lemma 9.23** (`I' = (t(x_∞) - r_*², t(x_∞) + r_*²) ∩ I^∞`,
shrunken below a later time, V-9 Claim 1): in the setting of Section 9.4, let `T ∈ I^∞` be
followed by a time `s' ∈ I^∞`, and let times `τ_i → T`. For every `δ > 0` there is a window
`(lo, hi) ∋ T` of length at most `δ`, below `s'`, whose closure lies in the times of `X^∞` and,
for large `i`, in the times of `X^i` and within `δ` of `τ_i`. -/
theorem Setting.exists_window (hS : Setting P C J H) {T : ℝ} (hT : T ∈ I none)
    (hlt : ∃ s' ∈ I none, T < s') {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 T)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ lo hi : ℝ, T ∈ Ioo lo hi ∧ hi - lo ≤ δ ∧ (∃ s' ∈ I none, hi < s') ∧
      Icc lo hi ⊆ (P none).times ∧
      ∀ᶠ n in atTop, Icc lo hi ⊆ (P (some n)).times ∧ ∀ w ∈ Icc lo hi, |w - τ n| < δ := by
  obtain ⟨s₀, hs₀, hs₀T⟩ := hS.leftOpen none T hT
  obtain ⟨s', hs', hTs'⟩ := hlt
  set lo := max ((s₀ + T) / 2) (T - δ / 4)
  set hi := min ((T + s') / 2) (T + δ / 4)
  have hlo₁ : (s₀ + T) / 2 ≤ lo := le_max_left _ _
  have hlo₂ : T - δ / 4 ≤ lo := le_max_right _ _
  have hlo₃ : lo < T := max_lt (by linarith) (by linarith)
  have hhi₁ : hi ≤ (T + s') / 2 := min_le_left _ _
  have hhi₂ : hi ≤ T + δ / 4 := min_le_right _ _
  have hhi₃ : T < hi := lt_min (by linarith) (by linarith)
  have hIcc : Icc lo hi ⊆ I none := fun w hw =>
    (hS.ordConnected none).out hs₀ hs' ⟨by linarith [hw.1], by linarith [hw.2]⟩
  refine ⟨lo, hi, ⟨hlo₃, hhi₃⟩, by linarith, ⟨s', hs', by linarith⟩,
    hIcc.trans (hS.fullyDefined none), ?_⟩
  filter_upwards [(hS.converges lo hi hIcc).2.1,
    hτ.eventually (Metric.ball_mem_nhds T (by positivity : 0 < δ / 4))] with n hn hτn
  refine ⟨hn.1.trans (hS.fullyDefined (some n)), fun w hw => ?_⟩
  rw [Real.dist_eq, abs_lt] at hτn
  obtain ⟨hτ₁, hτ₂⟩ := hτn
  rw [abs_lt]
  constructor <;> linarith [hw.1, hw.2]

/-- A null set misses a point of every nonempty open interval. -/
private theorem exists_mem_Ioo_notMem {a b : ℝ} (hab : a < b) {N : Set ℝ} (hN : volume N = 0) :
    ∃ w ∈ Ioo a b, w ∉ N := by
  by_contra h
  push Not at h
  have h0 : volume (Ioo a b) = 0 := measure_mono_null h hN
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

namespace Lemma923Map

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t}

/-- **The realization of a local flow limit in the flows of Section 9.4**: the maps
`φ_k : M' × I' → R^{idx k}` of the proof of Lemma 9.23 on the shrunken product domain
`space × (lo, hi)` below `sup I^∞` (V-9 Claim 1), along the subsequence `idx`.

`L` is a local flow limit of metric families shifted by the base times `τ` (re-centred at
`t(x_∞)` in the limit, `limitMetric`); `xs` are the points `x_i` of Definition 9.20 and `xInf`
their limit `x_∞`. The fields are:
- the subsequence `idx`, the convergence `x_i → x_∞` within `𝔉`, and a null set `E` off which,
  along every further subsequence, the standing assumptions hold with the time added to the
  time-wise set (`E_∞` of the proof, Lemma 6.3);
- the window `(lo, hi) ∋ t(x_∞)` below a time of `I^∞`, inside every time domain, whose times
  shifted by the base times lie in the window of `L`;
- the relatively compact open neighbourhood `space ∋ center` of the limit domain (`M'`);
- regular charts `chart k` of `X^{idx k}` defined (as a neighbourhood in `I^{idx k}`) on `[lo, hi]`,
  and injective maps `toCarrier k` from the limit domain into them, sending the centre to
  `x_{idx k}` at its time;
- `dist_le`: chart distances are at most the distances of the pulled-back metrics;
- `room`: a uniform radius `ρ₀` such that chart balls of radius `ρ₀` about points of the closure of
  `space` have compact closure and lift isometrically into the limit domain;
- `curvature`: `|Rm| ≤ ρ₀⁻²` on the backward parabolic neighbourhoods of radius `ρ₀` in the window.
These are the inputs of Claims 9.23.3–9.23.5 and Proposition 9.16 in chart form. -/
structure Realization (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ) (H : ℝ≥0)
    (L : LocalFlowLimit g y hst r R) (τ : ℕ → ℝ) (xInf : (P none).flow.SpaceTime)
    (xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime) where
  /-- The subsequence. -/
  idx : ℕ → ℕ
  /-- The subsequence is strictly increasing. -/
  strictMono_idx : StrictMono idx
  /-- `x_i → x_∞` within `𝔉` (journal Definition 6.10, time-wise set `J`). -/
  converges : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
    (fun o => (extend xInf xs o).point) J
  /-- The null set `E_∞`. -/
  E : Set ℝ
  /-- `E_∞` is null. -/
  volume_E : volume E = 0
  /-- Off `E_∞`, along every further subsequence, the convergence is time-wise. -/
  timewise : ∀ t₀ ∈ I none \ E, ∀ ρ : ℕ → ℕ, StrictMono ρ →
    Setting (fun o => P (o.map (idx ∘ ρ))) (C.reindex (Option.map (idx ∘ ρ))) (J ∪ {t₀}) H
  /-- The lower end of the window. -/
  lo : ℝ
  /-- The upper end of the window. -/
  hi : ℝ
  /-- `t(x_∞)` lies in the window. -/
  time_mem : (xInf.time : ℝ) ∈ Ioo lo hi
  /-- The window lies below a time of `I^∞`. -/
  below_top : ∃ s' ∈ I none, hi < s'
  /-- The window lies in the times of `X^∞`. -/
  times_none : Ioo lo hi ⊆ (P none).times
  /-- The window lies in the times of every `X^{idx k}`. -/
  times_some : ∀ k, Ioo lo hi ⊆ (P (some (idx k))).times
  /-- The window, shifted by the base times, lies in the window of `L`. -/
  window : ∀ k, ∀ w ∈ Ioo lo hi, w - τ (L.sub k) ∈ Ioo ((s + t) / 2) t
  /-- The base times are the times of the points `x_{idx k}`. -/
  base_time : ∀ k, τ (L.sub k) = ((xs (idx k)).time : ℝ)
  /-- The neighbourhood `M'` of the centre in the limit domain. -/
  space : Set L.domain
  /-- `M'` is open. -/
  isOpen_space : IsOpen space
  /-- `M'` is relatively compact. -/
  isCompact_closure_space : IsCompact (closure space)
  /-- `M'` contains the centre. -/
  center_mem_space : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space
  /-- The regular charts. -/
  chart : ∀ k, (P (some (idx k))).flow.RegularChart
  /-- The closed window lies in the times at which the chart interval is a neighbourhood. -/
  window_openTimes : ∀ k, Icc lo hi ⊆ (chart k).openTimes
  /-- The maps from the limit domain into the charts. -/
  toCarrier : ∀ k, L.domain → (chart k).Carrier
  /-- The maps into the charts are injective. -/
  injective_toCarrier : ∀ k, Function.Injective (toCarrier k)
  /-- The centre is sent to `x_{idx k}` at its time. -/
  base : ∀ k, ∃ h : ((xs (idx k)).time : ℝ) ∈ (chart k).times,
    (chart k).toSpaceTime (toCarrier k ⟨L.center, L.center_mem⟩, ⟨_, h⟩) = xs (idx k)
  /-- Chart distances are at most the distances of the pulled-back metrics. -/
  dist_le : ∀ k, ∀ w ∈ Ioo lo hi, ∀ p q : L.domain,
    riemannianEDistOf (I := 𝓡 (chart k).dim) ((chart k).metric w) (toCarrier k p)
      (toCarrier k q) ≤ riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q
  /-- The uniform radius. -/
  ρ₀ : ℝ
  /-- The uniform radius is positive. -/
  ρ₀_pos : 0 < ρ₀
  /-- Chart balls of radius `ρ₀` about points of the closure of `M'` are relatively compact and
  lift isometrically into the limit domain. -/
  room : ∀ k, ∀ w ∈ Ioo lo hi, ∀ p ∈ closure space,
    IsCompact (closure (riemannianBallOf ((chart k).metric w) (toCarrier k p) ρ₀)) ∧
    ∀ z, riemannianEDistOf (I := 𝓡 (chart k).dim) ((chart k).metric w) (toCarrier k p) z <
        ENNReal.ofReal ρ₀ →
      ∃ q : L.domain, toCarrier k q = z ∧
        riemannianEDistOf (L.pullback k (w - τ (L.sub k))) p q =
          riemannianEDistOf (I := 𝓡 (chart k).dim) ((chart k).metric w) (toCarrier k p) z
  /-- `|Rm| ≤ ρ₀⁻²` on the backward parabolic neighbourhoods of radius `ρ₀` in the window. -/
  curvature : ∀ k, ∀ p ∈ closure space, ∀ w₁ ∈ Ioo lo hi, ∀ w₂ ∈ Ioo lo hi, w₁ ≤ w₂ →
    ∀ z ∈ Bamler.StdParabolic.parabolicNbhd (chart k).metric (toCarrier k p) w₂ ρ₀ (-(w₂ - w₁)),
      curvDerivNorm 0 ((chart k).metric z.1) z.2 ≤ (ρ₀ ^ 2)⁻¹

namespace Realization

variable {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- The slice maps `φ_{k,w} : M' → X^{idx k}_w` of the realization, at times `w` of the window. -/
def slice (D : Realization P C J H L τ xInf xs) (k : ℕ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    (p : L.domain) : (P (some (D.idx k))).flow.Slice ⟨w, D.times_some k hw⟩ :=
  (D.chart k).slice ⟨w, (D.window_openTimes k (Ioo_subset_Icc_self hw)).1⟩ (D.toCarrier k p)

/-- The limit metric `g'_w = L.limit (w - t(x_∞))` on the limit domain, at the original time `w`
(the limit flow re-centred at `t(x_∞)`). -/
def limitMetric (_D : Realization P C J H L τ xInf xs) (w : ℝ) :
    SmoothRiemannianMetric 𝓘(ℝ, E) L.domain :=
  L.limit (w - xInf.time)

/-- **The good times of the window**: `w ∈ (lo, hi)` off `E_∞`, embedded for the limit, and every
flow `X^∞`, `X^{idx k}` intrinsic at `w` (`I' \ (E_∞ ∪ E')` of the proof of Lemma 9.23). -/
def IsGoodTime (D : Realization P C J H L τ xInf xs) (w : ℝ) : Prop :=
  ∃ hw : w ∈ Ioo D.lo D.hi, w ∉ D.E ∧ w ∈ C.times none ∧
    (P none).flow.IsIntrinsicAt ⟨w, D.times_none hw⟩ ∧
    ∀ k, (P (some (D.idx k))).flow.IsIntrinsicAt ⟨w, D.times_some k hw⟩

/-- **The realization along a further subsequence** `ρ`, with the local flow limit restricted
along `ρ` (`LocalFlowLimit.restrict`). -/
def restrict (D : Realization P C J H L τ xInf xs) (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    Realization P C J H (L.restrict ρ hρ) τ xInf xs where
  idx := D.idx ∘ ρ
  strictMono_idx := D.strictMono_idx.comp hρ
  converges := D.converges
  E := D.E
  volume_E := D.volume_E
  timewise t₀ ht₀ ρ' hρ' := D.timewise t₀ ht₀ (ρ ∘ ρ') (hρ.comp hρ')
  lo := D.lo
  hi := D.hi
  time_mem := D.time_mem
  below_top := D.below_top
  times_none := D.times_none
  times_some k := D.times_some (ρ k)
  window k := D.window (ρ k)
  base_time k := D.base_time (ρ k)
  space := D.space
  isOpen_space := D.isOpen_space
  isCompact_closure_space := D.isCompact_closure_space
  center_mem_space := D.center_mem_space
  chart k := D.chart (ρ k)
  window_openTimes k := D.window_openTimes (ρ k)
  toCarrier k := D.toCarrier (ρ k)
  injective_toCarrier k := D.injective_toCarrier (ρ k)
  base k := D.base (ρ k)
  dist_le k := D.dist_le (ρ k)
  ρ₀ := D.ρ₀
  ρ₀_pos := D.ρ₀_pos
  room k := D.room (ρ k)
  curvature k := D.curvature (ρ k)

variable (D : Realization P C J H L τ xInf xs)

/-- The subsequence of the restriction. -/
@[simp] theorem restrict_idx {ρ : ℕ → ℕ} (hρ : StrictMono ρ) (k : ℕ) :
    (D.restrict ρ hρ).idx k = D.idx (ρ k) :=
  rfl

/-- The window is nondegenerate. -/
theorem lo_lt_hi : D.lo < D.hi :=
  D.time_mem.1.trans D.time_mem.2

/-- **The base times converge to `t(x_∞)`**, since `x_i → x_∞` within `𝔉`. -/
theorem tendsto_base_time (D : Realization P C J H L τ xInf xs) :
    Tendsto (fun k => τ (L.sub k)) atTop (𝓝 (xInf.time : ℝ)) :=
  ((((MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ J).1 D.converges).1.comp
    D.strictMono_idx.tendsto_atTop).congr fun k => (D.base_time k).symm)

/-- **The times of the window, re-centred at `t(x_∞)`, are times of the limit flow** `L.limit`:
the limit of the shifted windows. -/
theorem sub_time_mem_Icc {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    w - (xInf.time : ℝ) ∈ Icc ((s + t) / 2) t :=
  isClosed_Icc.mem_of_tendsto (tendsto_const_nhds.sub D.tendsto_base_time)
    (Eventually.of_forall fun k => Ioo_subset_Icc_self (D.window k w hw))

/-- **Times of the window off `E_∞` are embedded for the limit**: the convergence along `idx` is
time-wise there, so the time is eventually a common time. -/
theorem mem_times_none {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hwE : w ∉ D.E) : w ∈ C.times none := by
  have hwI : w ∈ I none := (P none).subset (D.times_none hw)
  have hS := D.timewise w ⟨hwI, hwE⟩ id strictMono_id
  obtain ⟨-, hev, -⟩ := hS.converges w w (by simpa using hwI)
  obtain ⟨n, hn⟩ := hev.exists
  exact (hn.2 ⟨mem_union_right _ (mem_singleton w), left_mem_Icc.2 le_rfl⟩).2

/-- **The good times are co-null in the window** (the paper's `E_∞ ∪ E'` is null): `E_∞` is null,
the flows `X^{idx k}` are almost always intrinsic, and so is `X^∞` (journal Theorem 8.3, applied
to the time-wise subsequence). -/
theorem volume_not_isGoodTime : volume {w ∈ Ioo D.lo D.hi | ¬ D.IsGoodTime w} = 0 := by
  obtain ⟨w₀, hw₀, hw₀E⟩ := exists_mem_Ioo_notMem D.lo_lt_hi D.volume_E
  have hS := D.timewise w₀ ⟨(P none).subset (D.times_none hw₀), hw₀E⟩ id strictMono_id
  have hnone : (P none).flow.IsAlmostAlwaysIntrinsic :=
    hS.converges.isAlmostAlwaysIntrinsic (hS.ordConnected none) hS.hConcentrated
      hS.almostAlwaysIntrinsic
  have hsome (k : ℕ) : (P (some (D.idx k))).flow.IsAlmostAlwaysIntrinsic :=
    hS.almostAlwaysIntrinsic k
  refine measure_mono_null (t := D.E ∪
      Subtype.val '' {w : (P none).times | ¬ (P none).flow.IsIntrinsicAt w} ∪
      ⋃ k, Subtype.val '' {w : (P (some (D.idx k))).times |
        ¬ (P (some (D.idx k))).flow.IsIntrinsicAt w}) ?_
    (measure_union_null (measure_union_null D.volume_E hnone) (measure_iUnion_null hsome))
  rintro w ⟨hw, hng⟩
  by_contra hcon
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨⟨hwE, hwn⟩, hwk⟩ := hcon
  refine hng ⟨hw, hwE, D.mem_times_none hw hwE, ?_, fun k => ?_⟩
  · by_contra h
    exact hwn ⟨⟨w, D.times_none hw⟩, h, rfl⟩
  · by_contra h
    exact hwk k ⟨⟨w, D.times_some k hw⟩, h, rfl⟩

/-- **The countable dense set `Q` of good times** (proof of Lemma 9.23, l.5627): a countable set of
good times whose closure contains the window. -/
theorem exists_countable_dense_isGoodTime :
    ∃ Q : Set ℝ, Q.Countable ∧ (∀ w ∈ Q, D.IsGoodTime w) ∧ Ioo D.lo D.hi ⊆ closure Q := by
  have hG : Ioo D.lo D.hi ⊆ closure {w | D.IsGoodTime w} := by
    intro x hx
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨w, hw, hwN⟩ := exists_mem_Ioo_notMem (a := max D.lo (x - ε))
      (b := min D.hi (x + ε)) (lt_min (max_lt D.lo_lt_hi (by linarith [hx.2]))
        (max_lt (by linarith [hx.1]) (by linarith))) D.volume_not_isGoodTime
    have hw' : w ∈ Ioo D.lo D.hi :=
      ⟨(le_max_left _ _).trans_lt hw.1, hw.2.trans_le (min_le_left _ _)⟩
    refine ⟨w, by_contra fun h => hwN ⟨hw', h⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2, le_max_right D.lo (x - ε), min_le_right D.hi (x + ε)]
  obtain ⟨Q, hQc, hQG, hGQ⟩ := TopologicalSpace.exists_countable_dense_subset {w | D.IsGoodTime w}
  exact ⟨Q, hQc, hQG, hG.trans (closure_minimal hGQ isClosed_closure)⟩

end Realization

/-! ### Chart data -/

section ChartData

open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold

/-- A local pull-back of a restricted metric by an injective local diffeomorphism into the open
set is at least the ambient distance of the images. -/
private theorem riemannianEDistOf_le_localPullMetric {E' : Type} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace E' X] [IsManifold 𝓘(ℝ, E') ∞ X] [T2Space X] [TopologicalSpace Y]
    [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y] [T2Space Y]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E') Y) (U : TopologicalSpace.Opens Y) (f : X → U)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ f) (hinj : Function.Injective f) (a b : X) :
    riemannianEDistOf G (f a : Y) (f b) ≤
      riemannianEDistOf (localPullMetric (G.restrictOpen U) f hf) a b := by
  have hmetric : localPullMetric (G.restrictOpen U) f hf =
      pullbackMetricOfInjectiveLocalDiffeomorph (G.restrictOpen U) f hf hinj :=
    SmoothRiemannianMetric.ext_inner fun z v w => by
      rw [localPullMetric_inner, pullbackMetricOfInjectiveLocalDiffeomorph_inner]
  rw [hmetric, pullbackMetricOfInjectiveLocalDiffeomorph, edistOf_pullbackMetricCross]
  have h := riemannianEDistOf_le_restrictOpen (G.restrictOpen U) hf.image
    (diffeomorphOntoImage f hf hinj a) (diffeomorphOntoImage f hf hinj b)
  rw [diffeomorphOntoImage_apply, diffeomorphOntoImage_apply] at h
  exact (riemannianEDistOf_le_restrictOpen G U (f a) (f b)).trans h

variable {n : ℕ} {c : ℕ → ChartFlow.{u} n} {ρ τ' : ℝ} {hρ : 0 < ρ} {hτ' : 0 < τ'} {r₁ R₁ : ℝ}

/-- **Chart distances are at most pulled-back distances** (the field `dist_le` of a realization
built from chart data, before the transport along `castDim`): for a local flow limit of chart
flows `c i` restricted to their base balls `B_{g_i(t_i)}(y_i, ρ)` and shifted in time
(`exists_localFlowLimit_of_chartFlows`), the distance for `g_{sub k}(σ + t_{sub k})` between the
images of two points of the limit domain is at most their distance for the pulled-back metric at
the shifted time `σ`. -/
theorem riemannianEDistOf_domainMap_le
    (L : LocalFlowLimit (M := fun i => baseBall (c i).metric (c i).time (c i).point ρ)
      (fun i => (ballSolution (c i).metric (c i).time (c i).point ρ τ' hτ').base.metric)
      (fun i => baseBallCenter (c i).metric (c i).time (c i).point hρ) hst r₁ R₁)
    (k : ℕ) (σ : ℝ) (p q : L.domain) :
    riemannianEDistOf ((c (L.sub k)).metric (σ + (c (L.sub k)).time))
        (L.domainMap k p : (c (L.sub k)).Carrier) (L.domainMap k q) ≤
      riemannianEDistOf (L.pullback k σ) p q := by
  rw [L.pullback_eq_localPullMetric k σ, ballSolution_metric]
  exact riemannianEDistOf_le_localPullMetric _ _ (L.domainMap k)
    (L.isLocalDiffeomorph_domainMap k) (L.injective_domainMap k) p q

/-- **The centre of the limit domain goes to the base point** of the chart flow (the field `base`
of a realization built from chart data, before the transport along `castDim`). -/
theorem domainMap_center
    (L : LocalFlowLimit (M := fun i => baseBall (c i).metric (c i).time (c i).point ρ)
      (fun i => (ballSolution (c i).metric (c i).time (c i).point ρ τ' hτ').base.metric)
      (fun i => baseBallCenter (c i).metric (c i).time (c i).point hρ) hst r₁ R₁) (k : ℕ) :
    (L.domainMap k ⟨L.center, L.center_mem⟩ : (c (L.sub k)).Carrier) = (c (L.sub k)).point :=
  congrArg Subtype.val (L.chart_center k)

end ChartData

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence

end
