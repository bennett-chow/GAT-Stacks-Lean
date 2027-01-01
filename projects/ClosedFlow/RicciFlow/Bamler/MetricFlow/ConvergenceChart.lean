/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceLocalLimit
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
import RicciFlow.Bamler.MetricFlow.PointRepresentation
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic

/-!
# One member of the atlas form of Theorem 9.21 (the frozen interface F0)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`), in the setting of
`SmoothConvergence.Setting`: a sequence of metric flow pairs `P : ∀ o, MetricFlowPair (I o)`
(`none` is `∞`) converging within a correspondence `C`, time-wise on `J`.

The owner decided (2026-11-01) that Theorem 9.21 is formalized first in **atlas form**, label C:
instead of one exhaustion `U_1 ⊂ U_2 ⊂ …` of `R*` with global maps `ψ_i`, a countable locally
finite family of charts of `R*`, each carrying its own stage charts and the chartwise convergence
statements, along a further subsequence of every subsequence. This file freezes the definitions
of one atlas member, as drafted by scout S-L9 (the project notes, revising scout
S-924A's draft); they are the contract between the lead's lane L9 (which consumes atlas members)
and Air's lane L7 (which produces them from Lemma 9.23). The text of the definitions is the S-L9
probe's, verbatim except for line breaks and the namespace.

All declarations here are **definitions (label D)**. The field predicates and the pair and member
predicates are statement shapes of the assertions of Theorem 9.21; they are the atlas's statement
(the agreed exception to "no named `Prop` packaging a conclusion"), not hidden hypotheses. The
label C of the atlas form belongs to the theorem that will produce the atlas, not to these
definitions.

## Main definitions

- `CInfLocConvergesOn`, `pullFun`, `IsChartDensity`, `IsChartDensityBefore`: helpers
  (`C^∞_loc` convergence on `ℝ × M`, functions read through a chart, chart densities read at the
  relatively interior chart times `RegularChart.openTimes`).
- `MetricTendsto`, `ConvergesIff`, `ConjugateTendsto`: the chartwise forms of Theorem 9.21(a)
  (metric line), (c) and (f), for arbitrary data, so that they can be stated along subsequences.
- `ConvergenceChart`: **one atlas member**, the chartwise form of Theorem 9.21(a), (c), (f): a
  regular chart `lim` of `X^∞`, stage charts `chart n` of `X^n` and maps
  `toCarrier n : lim.Carrier → (chart n).Carrier`, so that `ψ_n(φ_∞(p, t)) = φ_n(toCarrier n p, t)`
  is time-preserving and `∂_t`-preserving by construction (the second line of (a) holds exactly).
  (c) and (f) are hereditary: they hold along every further subsequence.
- `UniformChartAt`: S-L9's weak form of the `r_*(α)` clause of Lemma 9.23.
- `TransitionsTendstoId` (Claim 9.21.1), `TimewiseTendsto` (Theorem 9.21(d)) and
  `HeatKernelPairTendsto` (Theorem 9.21(b)): the pair and member predicates of the atlas
  statement.

The density line of (a) and assertion (e) are not fields: they are to be derived from (f) (lane
item A0c). The V-9 corrections (the project notes) enter as the
domains `t < T none` in (f), `t < sup I^∞` in (d) and the sign `t < s` in (b).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

/-! ## Helpers (S-924A's, densities read at `openTimes`) -/

/-- **`C^∞_loc` convergence of functions on `ℝ × M` over a set `S`** (IC-45's format, as in
S-924A): `f k → fInf` locally uniformly on `S`, and in every smooth chart `c` of `ℝ × M` modelled
on `ℝ × ℝⁿ` the coordinate expressions converge with all derivatives on the compact subsets of
`c.target ∩ c.symm ⁻¹' S` (DifferentialGeometry's `MapCInfConvergenceOnCompacts`). This is the
`C^∞_loc` convergence of Theorem 9.21(e), (f) and of the density line of (a). Definition (D). -/
def CInfLocConvergesOn {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (S : Set (ℝ × M)) (f : ℕ → ℝ × M → ℝ)
    (fInf : ℝ × M → ℝ) : Prop :=
  TendstoLocallyUniformlyOn f fInf atTop S ∧
    ∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin n)),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' S)
        (fun k z => f k (c.symm z)) (fun z => fInf (c.symm z))

open scoped Classical in
/-- **A space-time function read through a regular chart**: `(t, p) ↦ f(φ(ι p, t))` for a map
`ι : M → φ.Carrier` into the chart manifold, and `0` off the chart times. With `ι = toCarrier n`
it is `f ∘ ψ_n` on the chart of an atlas member (Theorem 9.21(a), (e), (f)). Definition (D). -/
def pullFun {I' : Set ℝ} {F : MetricFlow.{u} I'} {M : Type w} (φ : F.RegularChart)
    (ι : M → φ.Carrier) (f : F.SpaceTime → ℝ) : ℝ × M → ℝ :=
  fun z => if h : z.1 ∈ φ.times then f (φ.toSpaceTime (ι z.2, ⟨z.1, h⟩)) else 0

/-- **`dμ_s = v dg_s` chartwise** for a conjugate heat flow `μ` of `F`: in every regular chart `φ`
and at every relatively interior chart time `s ∈ φ.openTimes`, the slice `y ↦ v(φ(y, s))` is
continuous and the pull-back `φ_s^* μ_s` is `v(φ(·, s)) dg'_s`. This pins the continuous version
of the density `v` of `μ` on the regular part (the `v^i` of Theorem 9.21(a)), in the form of
`comap_kernel_eq_withDensity_regularPartHeatKernel` (stated at `openTimes`). Definition (D). -/
def IsChartDensity {I' : Set ℝ} (F : MetricFlow.{u} I') (μ : F.ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) : Prop :=
  ∀ (φ : F.RegularChart) (s : ℝ) (hs : s ∈ φ.openTimes),
    Continuous (fun y => v (φ.toSpaceTime (y, ⟨s, hs.1⟩))) ∧
    Measure.comap (φ.slice ⟨s, hs.1⟩) (μ.probability ⟨s, φ.times_subset hs.1⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun y => ENNReal.ofReal (v (φ.toSpaceTime (y, ⟨s, hs.1⟩)))

/-- **`dμ_s = v dg_s` chartwise, before a time `t₀`**: `IsChartDensity` for a conjugate heat flow
`μ` over the truncation `I' ∩ (-∞, t₀)`, at the relatively interior chart times `s < t₀`. This is
"`dμ'_{i,t} = v'_i dg^i` on `R^i`" in Theorem 9.21(f). Definition (D). -/
def IsChartDensityBefore {I' : Set ℝ} (F : MetricFlow.{u} I') (t₀ : ℝ)
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio t₀ ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) : Prop :=
  ∀ (φ : F.RegularChart) (s : ℝ) (hs : s ∈ φ.openTimes) (hs₀ : s < t₀),
    Continuous (fun y => v (φ.toSpaceTime (y, ⟨s, hs.1⟩))) ∧
    Measure.comap (φ.slice ⟨s, hs.1⟩)
        (μ.probability ⟨s, ⟨φ.times_subset hs.1, hs₀⟩⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun y => ENNReal.ofReal (v (φ.toSpaceTime (y, ⟨s, hs.1⟩)))

variable {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
  (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)

/-! ## The fields, for arbitrary data (so that they can be stated along subsequences) -/

/-- **Theorem 9.21(a), metric line, chartwise**: for every compact `K` of the chart manifold of
`lim`, every compact time window `[a, b]` of `lim`, every order `m` and every `ε > 0`, for large
`n` the map `toCarrier n` is a local diffeomorphism and the pull-back of the stage metric
`(chart n).metric t` along it is `ε`-close to `lim.metric t` in `C^m(K)` (DifferentialGeometry's
`metricDerivNormSupOn`), uniformly for `t ∈ [a, b]`. The `∂_t` line of (a) holds exactly, since
`ψ_n(φ_∞(p, t)) = φ_n(toCarrier n p, t)` does not move time. A statement shape of the atlas form,
not a hypothesis. Definition (D). -/
def MetricTendsto (lim : (P none).flow.RegularChart)
    (chart : ∀ n : ℕ, (P (some n)).flow.RegularChart)
    (toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier) : Prop :=
  ∀ K : Set lim.Carrier, IsCompact K → ∀ a b : ℝ, Icc a b ⊆ lim.times →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ hn : IsLocalDiffeomorph (𝓡 lim.dim) (𝓡 (chart n).dim) ∞ (toCarrier n),
        ∀ t ∈ Icc a b, metricDerivNormSupOn K m
          (localPullMetric ((chart n).metric t) (toCarrier n) hn) (lim.metric t) (lim.metric t) < ε

/-- **Theorem 9.21(c), chartwise** (paper form, retained set `J`): for a point
`x_∞ = lim(p, t)` of the chart and points `x_n ∈ X^n`, `x_n → x_∞` within `C` (journal
Definition 6.10, `PointConvergesWithin`) if and only if, for large `n`, `x_n = φ_n(toCarrier n q,
s)` for chart coordinates `(q, s)` of `lim` converging to `(p, t)`, i.e. `x_n ∈ V_n` and
`ψ_n^{-1}(x_n) → x_∞`. A statement shape of the atlas form, not a hypothesis. Definition (D). -/
def ConvergesIff (lim : (P none).flow.RegularChart)
    (chart : ∀ n : ℕ, (P (some n)).flow.RegularChart)
    (toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier) : Prop :=
  ∀ (p : lim.Carrier) (t : lim.times) (xs : ∀ n, (P (some n)).flow.SpaceTime),
    C.PointConvergesWithin (fun o => (extend (lim.toSpaceTime (p, t)) xs o).time)
        (fun o => (extend (lim.toSpaceTime (p, t)) xs o).point) J ↔
      ∃ q : ℕ → lim.Carrier × ℝ, (∀ᶠ n in atTop, ∃ h : (q n).2 ∈ (chart n).times,
          (q n).2 ∈ lim.times ∧ (chart n).toSpaceTime (toCarrier n (q n).1, ⟨(q n).2, h⟩) = xs n) ∧
        Tendsto q atTop (𝓝 (p, (t : ℝ)))

/-- **Theorem 9.21(f), chartwise**, literal Definition 6.7 on compacts
(`ConjugateFlowConvergesWithinOnCompacts`), with variable terminal times `T o → T none` (the
output of `pointConvergesWithin_iff`, of Theorem 6.19, and Thm 9.24's `t*_i`) and any retained
set `J₀`: if conjugate heat flows `μ o` over `(P o).times ∩ (-∞, T o)` converge within `C` and
`v o` are their chart densities (`IsChartDensityBefore`), then `v_n ∘ ψ_n → v_∞` in `C^∞_loc` on
the chart, at times in the interior of the chart times and before `T none` (the V-9 domain
`t < T none`). A statement shape of the atlas form, not a hypothesis. Definition (D). -/
def ConjugateTendsto (lim : (P none).flow.RegularChart)
    (chart : ∀ n : ℕ, (P (some n)).flow.RegularChart)
    (toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier) : Prop :=
  ∀ T : Option ℕ → ℝ, Tendsto (fun n => T (some n)) atTop (𝓝 (T none)) →
    ∀ (μ : ∀ o, ((P o).flow.restrict
        (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
      (v : ∀ o, (P o).flow.SpaceTime → ℝ) (J₀ : Set ℝ),
      C.ConjugateFlowConvergesWithinOnCompacts (fun o => (P o).times ∩ Iio (T o))
        (fun _ => inter_subset_left) μ J₀ →
      (∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o)) →
      CInfLocConvergesOn (n := lim.dim) {z | z.1 ∈ interior lim.times ∧ z.1 < T none}
        (fun n => pullFun (chart n) (toCarrier n) (v (some n))) (pullFun lim id (v none))

/-! ## One member of the atlas (revised) -/

/-- **One member of the atlas form of Theorem 9.21**: the chartwise form of Theorem 9.21(a)
(metric line), (c) and (f), in the owner's atlas form (C) with scout S-L9's revisions of
S-924A's draft. A regular chart `lim` of `X^∞`, stage charts `chart n` of `X^n` and maps
`toCarrier n`, eventually injective local diffeomorphisms whose chart times contain those of
`lim`. For the L7 output `P` is the reindexed family `fun o => P₀ (o.map ns)` along the
chart's own subsequence `ns`, so every stage chart is genuine. (c) and (f) are hereditary: they
hold along every further subsequence `κ` (needed by the contradiction arguments of A3/A4 and by
restriction to subsequences in A2). A definition (D) of the atlas's statement shape. -/
structure ConvergenceChart where
  /-- The chart `φ_∞` of the limit flow `X^∞`; its image is the atlas member `U_α`. -/
  lim : (P none).flow.RegularChart
  /-- The stage charts of the flows `X^n`. -/
  chart : ∀ n : ℕ, (P (some n)).flow.RegularChart
  /-- The spatial parts of the maps `ψ_n`: `ψ_n(lim(p, t)) = (chart n)(toCarrier n p, t)`. -/
  toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier
  /-- For large `n`: the chart times contain those of `lim`, and `toCarrier n` is an injective
  local diffeomorphism. -/
  eventually_embedding : ∀ᶠ n in atTop, lim.times ⊆ (chart n).times ∧
    Function.Injective (toCarrier n) ∧
    IsLocalDiffeomorph (𝓡 lim.dim) (𝓡 (chart n).dim) ∞ (toCarrier n)
  /-- Theorem 9.21(a), metric line, chartwise. -/
  metric_tendsto : MetricTendsto P lim chart toCarrier
  /-- Theorem 9.21(c), chartwise, along every further subsequence `κ`. -/
  converges_iff : ∀ κ : ℕ → ℕ, StrictMono κ →
    ConvergesIff (fun o => P (o.map κ)) (C.reindex (Option.map κ)) J lim
      (fun k => chart (κ k)) (fun k => toCarrier (κ k))
  /-- Theorem 9.21(f), chartwise, along every further subsequence `κ`. -/
  conjugate_tendsto : ∀ κ : ℕ → ℕ, StrictMono κ →
    ConjugateTendsto (fun o => P (o.map κ)) (C.reindex (Option.map κ)) lim
      (fun k => chart (κ k)) (fun k => toCarrier (κ k))

/-- **The uniform chart clause at `x_∞`**, S-L9's weak form of the `r_*(α)` clause of
Lemma 9.23: one neighbourhood `W` of `x_∞`, independent of the subsequence, lies in the image of
an atlas member along a further subsequence `σ ∘ ns` of every subsequence `σ`, whose image lies
below a time of `I^∞` (below `sup I^∞`). It is the form in which L7 is to export Lemma 9.23 for
"`R*` is open and `R* ⊆ R^∞`" of Theorem 9.21. A statement shape, not a hypothesis.
Definition (D). -/
def UniformChartAt (xInf : (P none).flow.SpaceTime) : Prop :=
  ∃ W ∈ 𝓝 xInf, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) J,
      W ⊆ range K.lim.toSpaceTime ∧ ∀ z ∈ range K.lim.toSpaceTime, ∃ s ∈ I none, (z.time : ℝ) < s

variable {P C J}

/-- **Claim 9.21.1 for two atlas members, `C⁰` form per slice** (as in S-924A): where the two
limit charts meet at time `t`, the stage transition from `Kα` to `Kβ` tends to the limit
transition: for every `ε` there is `δ` such that, for large `n`, every point `p'` within `δ` of
`p` is sent by the stage charts to a point `q'` of `Kβ`'s chart within `ε` of the limit
transition `q''` of `p'`. A statement shape of the atlas form, not a hypothesis.
Definition (D). -/
def TransitionsTendstoId (Kα Kβ : ConvergenceChart P C J) : Prop :=
  ∀ (p : Kα.lim.Carrier) (q : Kβ.lim.Carrier) (t : ℝ) (hα : t ∈ Kα.lim.times)
    (hβ : t ∈ Kβ.lim.times), Kα.lim.toSpaceTime (p, ⟨t, hα⟩) = Kβ.lim.toSpaceTime (q, ⟨t, hβ⟩) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ p' : Kα.lim.Carrier,
      riemannianEDistOf (I := 𝓡 Kα.lim.dim) (Kα.lim.metric t) p p' < ENNReal.ofReal δ →
      ∃ (q' q'' : Kβ.lim.Carrier) (hαn : t ∈ (Kα.chart n).times) (hβn : t ∈ (Kβ.chart n).times),
        (Kα.chart n).toSpaceTime (Kα.toCarrier n p', ⟨t, hαn⟩) =
          (Kβ.chart n).toSpaceTime (Kβ.toCarrier n q', ⟨t, hβn⟩) ∧
        Kα.lim.toSpaceTime (p', ⟨t, hα⟩) = Kβ.lim.toSpaceTime (q'', ⟨t, hβ⟩) ∧
        riemannianEDistOf (I := 𝓡 Kβ.lim.dim) (Kβ.lim.metric t) q' q'' < ENNReal.ofReal ε

/-- **Theorem 9.21(d), chartwise** (V-9: a compact `L` in the slice, `t < sup I^∞`): along every
subsequence `ns` that is time-wise at `t` in the form of `Setting.converges` with `J ∪ {t}` (the
form of `Realization.timewise`, so that the Setting `W₁` lemmas apply), the embedded stage slice
points `φ^n_t(ψ_n(x))` converge in the ambient slice to `φ^∞_t(x)`, uniformly for `x` in the
chart image of `L`. A statement shape of the atlas form, not a hypothesis. Definition (D). -/
def TimewiseTendsto (K : ConvergenceChart P C J) : Prop :=
  ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ (t : ℝ) (ht : t ∈ K.lim.times),
    MetricFlowPair.ConvergesWithinOnCompacts (fun o => P (o.map ns)) (C.reindex (Option.map ns))
      (J ∪ {t}) →
    (∀ tm, IsGreatest (I none) tm → t < tm) →
    ∀ L : Set K.lim.Carrier, IsCompact L → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ p ∈ L,
      ∃ (hn : t ∈ (K.chart (ns k)).times) (hc : t ∈ C.commonTimes (some (ns k)) none),
        edist (C.embedding (some (ns k)) ⟨t, hc.1⟩
            ((K.chart (ns k)).slice ⟨t, hn⟩ (K.toCarrier (ns k) p)))
          (C.embedding none ⟨t, hc.2⟩ (K.lim.slice ⟨t, ht⟩ p)) < ENNReal.ofReal ε

/-- **Theorem 9.21(b), chartwise and pointwise** (V-9 sign `t < s`, as in S-924A): for points
`x = Kα.lim(p, s)` and `y = Kβ.lim(q, t)` with `t < s`, the heat kernels of the regular parts
(`regularPartHeatKernel`) at the stage points `(ψ_n(x), ψ_n(y))` converge to `K^∞(x; y)`. A
statement shape of the atlas form, not a hypothesis. Definition (D). -/
def HeatKernelPairTendsto (Kα Kβ : ConvergenceChart P C J) : Prop :=
  ∀ (p : Kα.lim.Carrier) (q : Kβ.lim.Carrier) (s t : ℝ) (hs : s ∈ Kα.lim.times)
    (ht : t ∈ Kβ.lim.times), t < s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ (hsn : s ∈ (Kα.chart n).times) (htn : t ∈ (Kβ.chart n).times),
        |(P (some n)).flow.regularPartHeatKernel
            ((Kα.chart n).toSpaceTime (Kα.toCarrier n p, ⟨s, hsn⟩))
            ((Kβ.chart n).toSpaceTime (Kβ.toCarrier n q, ⟨t, htn⟩)) -
          (P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime (p, ⟨s, hs⟩))
            (Kβ.lim.toSpaceTime (q, ⟨t, ht⟩))| < ε

end Bamler.MetricFlow.SmoothConvergence
