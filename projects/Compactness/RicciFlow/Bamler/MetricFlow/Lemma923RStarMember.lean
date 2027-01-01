/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.Lemma923RStarUniform

/-!
# RS-D2: the producer of the `r_*(α)` members of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5465–5476), the
clause on `r_*(α)`, with Definition 9.20 (`Def_smooth_convergence`, l.5413–5420) and Claim 9.23.2
(`Cl_inf_vp_positive`, l.5540–5592). This file is checkpoint RS-D2 of the `r_*(α)` lane
(the project notes §1 step 4, §2): the producer `exists_rStarMember`, from which RS-F
proves the margin form `Lemma923RStarMargin` (the B6 input of Theorem 9.24). Along every
subsequence it gives an atlas member of Theorem 9.21 whose limit chart passes through `x_∞`,
with a relatively compact chart ball of radius `2 r_*`, the window `(t(x_∞) ± r_*²)` and the stage
bounds of Definition 9.20 at one scale `ρ` over that ball and window. Here `r_*` and `ρ` depend
on `(H, α)` only.

## Route

Before the setting, from `(H, α)` alone:
- RS-D1's constants `r, α₀, δu, ρu, A'` (`Witness.exists_param_chartRealization_massPos`);
- the stage scale `ρ = min ρ₀ √(δu/4)`, with `ρ₀` of L-SH for the dimensions `n ≤ ⌊H/4⌋`
  (`ChartFlow.exists_uniform_shiftBounds`), so that `ρ² ≤ δu/4`;
- the radius `r_* = min (ρ/16) (ρu/8)`, so that `2 r_* < min (ρ/4) (ρu/2)`, `r_*² < ρ²` and
  `r_*² + ρ² < δu`.

Along each subsequence `σ`, RS-D1 gives a chart realization `D` with `MassPos` and the uniform
shape `(δu, ρu, A')`. The member is that of the L7 export
(`Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn`): a limit map `Φ`
(`MassPos`), a kernel extension `X`, `HeatField` (L6b), `ConjugateField` (S6 and S7(a)),
Theorem 9.21(c) (CP-c4) and (f) (`conjugateTendsto_toRegularChart_all`), and A0d's
`toConvergenceChart` along `ns = D.idx ∘ Φ.d`, rebuilt over `σ ∘ ns` by
`ConvergenceChart.ofMapMap`. Its limit chart is `φ_∞ = X.toRegularChart hheat hconj`, so:
- the centre `ULift.up x'` of the carrier `ULift M'` maps to `x_∞` at `t(x_∞)`
  (`toRegularChart_toSpaceTime_center`);
- the window `(t(x_∞) - r_*², t(x_∞) + r_*²)` lies in the open window `(lo, hi)`
  (`UniformShape`, `r_*² < δu`), hence in `openTimes`;
- the chart ball of radius `2 r_* ≤ ρu` about the centre for `uliftMetric (g'_{t(x_∞)}|M')` is
  relatively compact (gap M12): it lies in the closed `g'_{t(x_∞)}`-ball of radius `ρu`, which is
  compact and inside `M'` (`UniformShape.closedBall`), since restriction to `M'` does not decrease
  distances;
- at chart points within `2 r_*` of the centre and times within `r_*²` of `t(x_∞)`, the stage
  bounds at scale `ρ` are UC-H's base-time core `Realization.eventually_stageBounds_of_base`
  (gap M12) at `R₀ = 2 r_*`, with the base bounds `IsChartRealization.bounds_base`, the
  dimension `IsChartRealization.dim_eq` and L-SH at `(r, α₀) ↦ (ρ, α')`, pulled back along
  `((q, s), k) ↦ ((q.down, s), Φ.d k)`.

Dimension `0` needs no separate case: `conjugateField_of_isChartRealization_all` and
`conjugateTendsto_toRegularChart_all` cover every dimension.

## Main definitions

- `RStarMember`: the member clause along one subsequence (the text frozen in the lane's probe,
  the project notes l.498–512).
- `Lemma923Map.KernelExtension.chartCenter`: the centre of `φ_∞`, a point of its carrier.

## Main results

- `Lemma923Map.KernelExtension.mem_openTimes_toRegularChart`: the window times are relatively
  interior times of `φ_∞`.
- `Lemma923Map.KernelExtension.isCompact_closure_riemannianBallOf_chartCenter`: the chart balls of
  radius `≤ ρu` about the centre are relatively compact in the carrier (M12).
- `Lemma923Map.KernelExtension.eventually_stageBounds_of_lt_chartCenter`: UC-H at the chart points
  of `φ_∞` near the centre, from the base-time core (M12).
- `Lemma923Map.Realization.IsChartRealization.exists_rStarMember`: the member clauses for a chart
  realization with `MassPos` and a uniform shape.
- `exists_rStarMember`: **the producer**. For every `H` and `α > 0` there are `r_*, ρ > 0` such
  that, under the hypotheses of the margin form, `RStarMember` holds along every subsequence.

## Labels

`RStarMember` and `chartCenter` are definitions (D). `exists_rStarMember` is **C**, on the
statement-level grounds of `φ_∞` inherited from UC-H and UC7: the corrected domain (the open window
`(lo, hi)` for `I'` and `M' = D.space`) and the subsequential atlas form. The two time margins are
hypotheses of the margin form, not grounds for C. The proof of the margin form does not use
Lemma 9.15(a): forward positivity comes from UC3 with RS-C's stage mass inside RS-D1's window.
`Realization.IsChartRealization.exists_rStarMember` is C given its hypotheses, on the same grounds,
as `exists_convergenceChart_stageBoundsOn`. `mem_openTimes_toRegularChart`,
`isCompact_closure_riemannianBallOf_chartCenter` and `eventually_stageBounds_of_lt_chartCenter`
are C given their hypotheses (`HeatField`, `ConjugateField`; `UniformShape`; for the last the base
bounds, `ShiftBounds` and the numerical conditions), on the statement-level grounds of `φ_∞` and
on `MassPos` through `Φ`, as UC-H's `stageBounds_parabolicBall`. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Topology
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

attribute [local instance] borelOf

/-! ### The member clause -/

/-- **The `r_*(α)` member along one subsequence** (the export interface of RS-D, consumed by
RS-F). Along a further subsequence `σ ∘ ns` there is an atlas member `K` of Theorem 9.21 with a
point `c` of the carrier of its limit chart such that:
- the limit chart maps `c` to `x_∞` at the relatively interior time `t(x_∞)`;
- the chart ball `B_{g'_{t(x_∞)}}(c, 2 r_*)` has compact closure;
- the window `(t(x_∞) - r_*², t(x_∞) + r_*²)` consists of relatively interior times;
- at every chart point `(q, t)` with `d_{g'_{t(x_∞)}}(c, q) < 2 r_*` and `|t - t(x_∞)| < r_*²`,
  for chart coordinates near `(q, t)` and all large `k`, the stage chart flows have the bounds of
  Definition 9.20 at the scale `ρ`, with windows `[s - ρ², s + ρ²]` in the open stage times. -/
def RStarMember {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)
    (xInf : (P none).flow.SpaceTime) (rStar ρ : ℝ) (σ : ℕ → ℕ) : Prop :=
  ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) J,
    ∃ (c : K.lim.Carrier) (hT : (xInf.time : ℝ) ∈ K.lim.openTimes),
      K.lim.toSpaceTime (c, ⟨_, hT.1⟩) = xInf ∧
      IsCompact (closure (riemannianBallOf (K.lim.metric xInf.time) c (2 * rStar))) ∧
      Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + rStar ^ 2) ⊆ K.lim.openTimes ∧
      ∀ q : K.lim.Carrier,
        riemannianEDistOf (K.lim.metric xInf.time) c q < ENNReal.ofReal (2 * rStar) →
        ∀ t : ℝ, t ∈ Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + rStar ^ 2) →
        ∃ α' : ℝ, 0 < α' ∧ ∀ᶠ y in 𝓝 (q, t) ×ˢ (atTop : Filter ℕ),
          ((K.chart y.2).toChartFlow (K.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α' ∧
            Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (K.chart y.2).openTimes

/-! ### The chart `φ_∞` near its centre -/

namespace Lemma923Map

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

attribute [local instance] LocalFlowLimit.sigmaCompactSpace_opens uliftChartedSpace
  isManifold_ulift

namespace KernelExtension

section Triple

variable {n : ℕ} {c : ℕ → ChartFlow.{w} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}
  {L : ChartFlowLimit c hr r₁ R₁} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **The window times are relatively interior times of `φ_∞`**: every `w ∈ (lo, hi)` lies in
`openTimes` of `X.toRegularChart hheat hconj`, whose time interval is the open window
(`toRegularChart_times_mem_nhdsWithin`). -/
theorem mem_openTimes_toRegularChart (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    w ∈ (X.toRegularChart hheat hconj).openTimes :=
  ⟨hw, X.toRegularChart_times_mem_nhdsWithin hheat hconj hw⟩

/-- **The centre of `φ_∞`**: the point `ULift.up x'` of the carrier `ULift M'` of
`X.toRegularChart hheat hconj` over the centre `x'` of the local flow limit. It is mapped to `x_∞`
at the time `t(x_∞)` (`toRegularChart_toSpaceTime_center`). -/
def chartCenter (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField) :
    (X.toRegularChart hheat hconj).Carrier :=
  ULift.up ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩

/-- **The chart balls of `φ_∞` about its centre are relatively compact** (gap M12 of the lane's
plan). For a realization of uniform shape `(δu, ρu, A')`, at every window time `w` and radius
`a ≤ ρu`, the ball of radius `a` about the centre for the chart metric `uliftMetric (g'_w|M')` of
`φ_∞` has compact closure in the carrier `ULift M'`. The ball lies over the closed `g'_w`-ball of
radius `ρu` of `L.domain` (`riemannianEDistOf_uliftMetric`; restriction does not decrease
distances, `riemannianEDistOf_le_restrictOpen`), which is compact and inside `M'`
(`UniformShape.closedBall`); its trace on `ULift M'` is compact and closed. -/
theorem isCompact_closure_riemannianBallOf_chartCenter (X : KernelExtension Φ Cs)
    (hheat : X.HeatField) (hconj : X.ConjugateField) {δu ρu A' : ℝ}
    (hsh : D.UniformShape δu ρu A') {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) {a : ℝ} (ha : a ≤ ρu) :
    IsCompact (closure (riemannianBallOf ((X.toRegularChart hheat hconj).metric w)
      (X.chartCenter hheat hconj) a)) := by
  obtain ⟨hK, hKs⟩ := hsh.closedBall w hw
  set B := riemannianClosedBallOf (D.limitMetric w) ⟨L.center, L.center_mem⟩ ρu with hBdef
  set K₁ : Set (ULift.{u} D.spaceOpens) := {q | ((q.down : D.spaceOpens) : L.domain) ∈ B}
    with hK₁def
  have hcont : Continuous fun q : ULift.{u} D.spaceOpens => ((q.down : D.spaceOpens) : L.domain) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hK₁c : IsClosed K₁ :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).preimage hcont
  have hK₁ : IsCompact K₁ := by
    have h1 : IsCompact (((↑) : D.spaceOpens → L.domain) ⁻¹' B) :=
      IsInducing.subtypeVal.isCompact_preimage' hK fun x hx => ⟨⟨x, hKs hx⟩, rfl⟩
    exact Homeomorph.ulift.isCompact_preimage.2 h1
  refine hK₁.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => ?_) hK₁c)
  have hq' : riemannianEDistOf ((D.limitMetric w).restrictOpen D.spaceOpens)
      ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩ (ULift.down (q : ULift.{u} D.spaceOpens)) <
        ENNReal.ofReal a :=
    (riemannianEDistOf_uliftMetric _ _ _).symm.trans_lt hq
  change riemannianEDistOf (D.limitMetric w) ⟨L.center, L.center_mem⟩
    ((ULift.down (q : ULift.{u} D.spaceOpens) : D.spaceOpens) : L.domain) ≤ ENNReal.ofReal ρu
  exact ((riemannianEDistOf_le_restrictOpen _ _ _ _).trans hq'.le).trans
    (ENNReal.ofReal_le_ofReal ha)

/-- **UC-H at the chart points of `φ_∞` near its centre** (base-time form, gap M12). If `q` lies
within `R₀ < min (ρ/4) (ρu/2)` of the centre for the chart metric of `φ_∞ = X.toRegularChart` at
`t(x_∞)`, and `|t - t(x_∞)| < ρ²`, `|t - t(x_∞)| + ρ² < δu`, then for chart coordinates `(q', s)`
near `(q, t)` and all large `k` the stage chart flow at `(stageMap k q', s)` has the bounds of
Definition 9.20 at `(ρ, α')` and `[s - ρ², s + ρ²]` lies in the open stage times. The chart
distance at `t(x_∞)` dominates the distance for `g'_{t(x_∞)} = L.limit 0`
(`riemannianEDistOf_uliftMetric`, `riemannianEDistOf_le_restrictOpen`), so UC-H's base-time core
`Realization.eventually_stageBounds_of_base` applies at `q.down`; it is pulled back along
`((q', s), k) ↦ ((q'.down, s), Φ.d k)`. -/
theorem eventually_stageBounds_of_lt_chartCenter (X : KernelExtension Φ Cs)
    (hheat : X.HeatField) (hconj : X.ConjugateField) (hdim : ∀ k, (D.chart k).dim = n)
    (hbase : ∀ k, ((D.chart k).toChartFlow (D.toCarrier k ⟨L.center, L.center_mem⟩)
      (τ (L.sub k))).Bounds r α)
    {δu ρu A' : ℝ} (hsh : D.UniformShape δu ρu A') {ρ α' : ℝ}
    (hshift : ShiftBounds.{u} n r α ρ α') {R₀ : ℝ} (hR : R₀ < min (ρ / 4) (ρu / 2))
    {q : (X.toRegularChart hheat hconj).Carrier}
    (hq : riemannianEDistOf ((X.toRegularChart hheat hconj).metric xInf.time)
      (X.chartCenter hheat hconj) q < ENNReal.ofReal R₀)
    {t : ℝ} (ht₁ : |t - xInf.time| < ρ ^ 2) (ht₂ : |t - xInf.time| + ρ ^ 2 < δu) :
    ∀ᶠ y in 𝓝 (q, t) ×ˢ (atTop : Filter ℕ),
      ((D.chart (Φ.d y.2)).toChartFlow (X.stageMap hheat hconj y.2 y.1.1) y.1.2).Bounds ρ α' ∧
        Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart (Φ.d y.2)).openTimes := by
  have hR0 : 0 < R₀ := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hq)
  have hq' : riemannianEDistOf ((D.limitMetric xInf.time).restrictOpen D.spaceOpens)
      ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩ (ULift.down (q : ULift.{u} D.spaceOpens)) <
        ENNReal.ofReal R₀ :=
    (riemannianEDistOf_uliftMetric _ _ _).symm.trans_lt hq
  have hp₀ : riemannianEDistOf (L.limit 0) ⟨L.center, L.center_mem⟩
      ((ULift.down (q : ULift.{u} D.spaceOpens) : D.spaceOpens) : L.domain) ≤
        ENNReal.ofReal R₀ := by
    have h := (riemannianEDistOf_le_restrictOpen _ _ _ _).trans hq'.le
    simpa only [Realization.limitMetric, sub_self] using h
  have hcore := D.eventually_stageBounds_of_base hdim hbase hsh hshift hR0.le hp₀ hR ht₁ ht₂
  have hcont : Continuous fun x : (X.toRegularChart hheat hconj).Carrier × ℝ =>
      ((x.1.down.1 : L.domain), x.2) :=
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).prodMk
      continuous_snd
  have hT : Tendsto (fun y : ((X.toRegularChart hheat hconj).Carrier × ℝ) × ℕ =>
      (((y.1.1.down.1 : L.domain), y.1.2), Φ.d y.2)) (𝓝 (q, t) ×ˢ atTop)
      (𝓝 ((q.down.1 : L.domain), t) ×ˢ atTop) :=
    (hcont.tendsto (q, t)).prodMap Φ.strictMono_d.tendsto_atTop
  exact hT.eventually hcore

end Triple

end KernelExtension

/-! ### The member of a chart realization -/

section ChartRealization

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {hrc : 0 < rc} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **The `r_*` member of a chart realization** (label C given its hypotheses; see the module
Labels). Let `D` be a chart realization with the bounds `hb` of Definition 9.20, the chart windows
`hwk`, `MassPos` and the uniform shape `(δu, ρu, A')`, let L-SH hold at the scales
`(rc, α) ↦ (ρ, α')`, and let `r_* > 0` with `2 r_* < min (ρ/4) (ρu/2)`, `r_*² < ρ²` and
`r_*² + ρ² < δu`. Then along `ns = D.idx ∘ Φ.d` there is an atlas member `K` with the clauses of
`RStarMember` at `(r_*, ρ)`. `K` is A0d's `toConvergenceChart` for a limit map `Φ` and a kernel
extension `X`, as in `exists_convergenceChart_stageBoundsOn`, with limit chart
`φ_∞ = X.toRegularChart hheat hconj` and centre `chartCenter`:
- `φ_∞` maps the centre to `x_∞` at the relatively interior time `t(x_∞)`;
- the chart ball of radius `2 r_*` about the centre at `t(x_∞)` is relatively compact
  (`isCompact_closure_riemannianBallOf_chartCenter`);
- the window `(t(x_∞) - r_*², t(x_∞) + r_*²)` lies in `(lo, hi)`, hence in `openTimes`;
- the stage bounds hold at the scale `ρ` at every chart point within `2 r_*` of the centre and
  every time of the window (`eventually_stageBounds_of_lt_chartCenter`). -/
theorem Realization.IsChartRealization.exists_rStarMember (hC : D.IsChartRealization ψ hn yk)
    {α : ℝ}
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (hmp : D.MassPos) {δu ρu A' : ℝ} (hsh : D.UniformShape δu ρu A') {ρ α' : ℝ}
    (hα' : 0 < α') (hshift : ShiftBounds.{u} n rc α ρ α') {rStar : ℝ} (hr : 0 < rStar)
    (hrρ : 2 * rStar < min (ρ / 4) (ρu / 2)) (hrt : rStar ^ 2 < ρ ^ 2)
    (hrd : rStar ^ 2 + ρ ^ 2 < δu) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map ns)) (C.reindex (Option.map ns)) J,
      ∃ (c : K.lim.Carrier) (hT : (xInf.time : ℝ) ∈ K.lim.openTimes),
        K.lim.toSpaceTime (c, ⟨_, hT.1⟩) = xInf ∧
        IsCompact (closure (riemannianBallOf (K.lim.metric xInf.time) c (2 * rStar))) ∧
        Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + rStar ^ 2) ⊆ K.lim.openTimes ∧
        ∀ q : K.lim.Carrier,
          riemannianEDistOf (K.lim.metric xInf.time) c q < ENNReal.ofReal (2 * rStar) →
          ∀ t : ℝ, t ∈ Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + rStar ^ 2) →
          ∃ α' : ℝ, 0 < α' ∧ ∀ᶠ y in 𝓝 (q, t) ×ˢ (atTop : Filter ℕ),
            ((K.chart y.2).toChartFlow (K.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α' ∧
              Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (K.chart y.2).openTimes := by
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat : X.HeatField := X.heatField_of_isChartRealization hC hb hwk
  have hconj : X.ConjugateField := X.conjugateField_of_isChartRealization_all hC hb hwk
  have hρu : 2 * rStar ≤ ρu := by have := min_le_right (ρ / 4) (ρu / 2); linarith
  have hδ : rStar ^ 2 < δu := by nlinarith [sq_nonneg ρ]
  have hwin : Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + rStar ^ 2) ⊆ Ioo D.lo D.hi :=
    fun t ht => ⟨by linarith [hsh.lo_le, ht.1], by linarith [hsh.le_hi, ht.2]⟩
  refine ⟨D.idx ∘ Φ.d, D.strictMono_idx.comp Φ.strictMono_d,
    X.toConvergenceChart hheat hconj hC.isSmooth (X.convergesIff_toRegularChart_comp hheat hconj)
      (X.conjugateTendsto_toRegularChart_all hheat hconj hC hb hwk),
    X.chartCenter hheat hconj, X.mem_openTimes_toRegularChart hheat hconj D.time_mem,
    X.toRegularChart_toSpaceTime_center hheat hconj,
    X.isCompact_closure_riemannianBallOf_chartCenter hheat hconj hsh D.time_mem hρu,
    fun t ht => X.mem_openTimes_toRegularChart hheat hconj (hwin ht),
    fun q hq t ht => ⟨α', hα', ?_⟩⟩
  have h1 : |t - xInf.time| < rStar ^ 2 :=
    abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact X.eventually_stageBounds_of_lt_chartCenter hheat hconj hC.dim_eq
    (Realization.IsChartRealization.bounds_base hC hb) hsh hshift hrρ hq (by linarith)
    (by linarith)

end ChartRealization

end Lemma923Map

/-! ### The producer -/

open ChartFlow Lemma923Map

/-- **RS-D2: the producer of the `r_*(α)` members** (Bamler 2023, Lemma 9.23, the clause on
`r_*(α)`; label **C**, see the module Labels). For every `H` and `α > 0` there are `r_*, ρ > 0`,
depending only on `(H, α)`, such that the following holds in every setting of Section 9.4 with
constant `H`. Let the convergence be smooth at `x_∞` with a witness of scale in `[α, α⁻¹]`, with
`liminf |B(xᵢ, r)| ≥ α` and eventually `vⁱ(xᵢ) ≥ α`, and let `I^∞` contain a time at most
`t(x_∞) - α` and a time at least `t(x_∞) + α` (the margin form). Then `RStarMember` holds at
`(r_*, ρ)` along every subsequence `σ`.

Here `r, α₀, δu, ρu, A'` are RS-D1's constants, `ρ = min ρ₀ √(δu/4)` with `ρ₀` of L-SH for the
dimensions `n ≤ ⌊H/4⌋`, and `r_* = min (ρ/16) (ρu/8)`. Along `σ`, RS-D1's chart realization gives
the member through `Realization.IsChartRealization.exists_rStarMember`, rebuilt over `σ ∘ ns` by
`ConvergenceChart.ofMapMap`. The hypothesis `H ≤ α⁻¹` of the frozen text is not used: the chart
dimensions are at most `⌊H/4⌋` in every setting with constant `H`, and the constants are minima
over them.

The two margins are hypotheses, not grounds for C. The proof of the margin form does not use
Lemma 9.15(a): forward positivity comes from UC3 with RS-C's stage mass inside RS-D1's window. -/
theorem exists_rStarMember (H : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    ∃ rStar ρ : ℝ, 0 < rStar ∧ 0 < ρ ∧
    ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
      (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ),
      Setting P C J H → ∀ (hI : ∀ o, (P o).times.OrdConnected)
      (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
      (xInf : (P none).flow.SpaceTime) (wit : Witness C J hI hIn hcompat xInf),
      α ≤ wit.scale → wit.scale ≤ α⁻¹ → (H : ℝ) ≤ α⁻¹ →
      ENNReal.ofReal α ≤
        liminf (fun n => regularBallVolume hI hIn hcompat (some n) (wit.point n) wit.scale) atTop →
      (∀ᶠ n in atTop, α ≤ nonterminalDensity (hI (some n)) (P (some n)).conjugate (wit.point n)) →
      (∃ s ∈ I none, s ≤ (xInf.time : ℝ) - α) →
      (∃ s ∈ I none, (xInf.time : ℝ) + α ≤ s) →
      ∀ σ : ℕ → ℕ, StrictMono σ → RStarMember P C J xInf rStar ρ σ := by
  obtain ⟨r, hr, α₀, δu, ρu, A', hα₀, hδu, hρu, -, hD⟩ :=
    Witness.exists_param_chartRealization_massPos.{u, v} H hα
  obtain ⟨ρ₀, hρ₀, hsb⟩ := ChartFlow.exists_uniform_shiftBounds.{u} ⌊(H : ℝ) / 4⌋₊ hr hα₀
  set ρ : ℝ := min ρ₀ (Real.sqrt (δu / 4)) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (Real.sqrt_pos.2 (by positivity))
  have hρ2 : ρ ^ 2 ≤ δu / 4 := by
    have h := pow_le_pow_left₀ hρ.le (min_le_right ρ₀ (Real.sqrt (δu / 4))) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  set rStar : ℝ := min (ρ / 16) (ρu / 8) with hrdef
  have hr0 : 0 < rStar := lt_min (by positivity) (by positivity)
  have hr1 : rStar ≤ ρ / 16 := min_le_left _ _
  have hr2 : rStar ≤ ρu / 8 := min_le_right _ _
  have hrρ : 2 * rStar < min (ρ / 4) (ρu / 2) := lt_min (by linarith) (by linarith)
  have hrr : rStar * rStar ≤ ρ / 16 * (ρ / 16) := mul_le_mul hr1 hr1 hr0.le (by positivity)
  have hrt : rStar ^ 2 < ρ ^ 2 := by nlinarith
  have hrd : rStar ^ 2 + ρ ^ 2 < δu := by nlinarith
  refine ⟨rStar, ρ, hr0, hρ, ?_⟩
  intro I P A C J hS hI hIn hcompat xInf wit h1 h2 _ h4 h5 hm₀ hm₁ σ hσ
  obtain ⟨n, hnN, φ₀, -, ψ, hn, yk, hb, hwk, -, L, D, hC, hmp, hsh⟩ :=
    hD P C J hS hI hIn hcompat xInf wit h1 h2 h4 h5 hm₀ hm₁ σ hσ
  obtain ⟨α', hα', hshift⟩ := hsb ρ ⟨hρ, min_le_left _ _⟩ n hnN
  obtain ⟨ns, hns, K, c, hT, hc, hK, hwin, hst⟩ :=
    Realization.IsChartRealization.exists_rStarMember (P := fun o => P (o.map σ))
      (C := C.reindex (Option.map σ)) (xs := fun k => wit.point (σ k)) (φ₀ := φ₀) (ψ := ψ)
      (L := L) (D := D) hC hb hwk hmp hsh hα' hshift hr0 hrρ hrt hrd
  exact ⟨ns, hns, K.ofMapMap, c, hT, hc, hK, hwin, hst⟩

end Bamler.MetricFlow.SmoothConvergence

end
