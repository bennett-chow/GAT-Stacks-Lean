/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationConstruct
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure

/-!
# The stage identity of the chart densities in the realization of Lemma 9.23

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), Claims
9.23.2–9.23.4. In the proof, the conjugate heat kernels `ν^i` of the flows `X^i` are pulled back by
the embeddings `φ_i` of the regular charts (Definition 9.20), and by Definition 9.11 (5) the
pull-backs are `v^i dg^i` for conjugate heat densities `v^i` of the chart flows; these densities
subconverge (Claim 9.23.2), which is the source of the mass input `MassPos`.

This file is the measure bridge of that step (checkpoint CP-M-b, part b1) for a chart realization
`D` of chart data `(φ₀, ψ, yk)` (`Realization.IsChartRealization`). The density of a conjugate heat
flow in the chart `ψ i` (`RegularChart.chartConjugateDensity`, FB-8) is read on the base ball of
the local flow limit through `uncast` and shifted by the base time; the stage identity
`φ_{k,w}^* μ_w = u_{L.sub k}(w - t_k, φ_k(·)) dg'_k(w - t_k)` is proved for it, and transported to
the realization along its chart link. The analytic hypotheses of the density limit (IC-45) for the
same densities are in `Lemma923MapStageDensityHyp`.

Two families are provided:
- **the pair's own conjugate flow** (CP-M's input of the density positivity step, IC-72):
  `chartFlowDensity`, with the conjugate heat flow of `X^{φ₀ i}` restricted to the chart window
  `(t_i - r², t_i + r²)`;
- **an arbitrary family of conjugate heat flows** (L6c's input, flow-generic): `chartFlowDensityOf`,
  with a conjugate heat flow `μ m` of `X^m` over an order-connected `Jm m`, indexed by the pair
  index `m`, the chart `ψ i` reading `μ (φ₀ i)`.

## Main definitions

- `ChartFlow.ballFun c h r v`: a function `v` on the carrier of a chart flow `c`, read on the base
  ball of `c.castDim h` through `uncast` and shifted by the base time: `(σ, x) ↦ v(σ + t, x)`.
- `Lemma923Map.chartFlowDensity`, `Lemma923Map.chartFlowDensityOf`: the chart densities `u_i`.
- `Lemma923Map.Realization.StageIdentity`, `Lemma923Map.Realization.StageIdentityOf`: the `k`-th
  clause of the stage identity for an arbitrary chart triple.

## Main results

- `RegularChart.comap_slice_comp_eq_withDensity` (CP-M.1): a chart density identity
  `φ_t^* ν = f dg'_t` pulls back along an injective local isometry `χ` to `(φ_t ∘ χ)^* ν =
  (f ∘ χ) dg`.
- `ChartFlowLimit.isSolutionOn_toSolutionOn`, `ChartFlowLimit.Icc_window_subset_carrier`,
  `ChartFlowLimit.Ioo_window_subset_regular`: the hypotheses `hS`, `hslab`, `hreg` of IC-45 for a
  local flow limit of chart flows, with the time interval `[-r², r²]`.
- `Lemma923Map.Ioo_subset_times_of_window`: the chart window lies in the pair's times.
- `Lemma923Map.comap_slice_toChart_eq_withDensity`: the stage identity in the chart data.
- `Realization.measurableEmbedding_slice_of_isSmooth` (CP-M.2a): the hypothesis `hemb` of IC-72.
- `Realization.stageIdentity_chart`, `Realization.stageIdentity_chart_of`: the stage identity of
  the chart triples of the chart data.
- `Realization.IsChartRealization.comap_slice_eq_withDensity` (CP-M.2b): the hypothesis `hν` of
  IC-72 for `chartFlowDensity`, in its exact binder form;
  `Realization.IsChartRealization.comap_slice_eq_withDensity_chartFlowDensityOf`: its
  flow-generic form at the times of `Jm (idx k)` with a later time.

## Implementation notes

All measure statements are elaborated with the Borel structures `borelOf` and with
`Subtype.instMeasurableSpace` erased, as in `SmoothConvergenceDensityPositivity`, so that their
measurable spaces are those of IC-72's binders. Times enter the stage identity through equations
`σ + t = s` (`ChartFlow.ballFun_of_add_eq`), never by rewriting `w - t + t` inside a metric.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

/-! ### CP-M.1: pulling a chart density back along a local isometry -/

namespace Bamler.MetricFlow.RegularChart

variable {I : Set ℝ} {F : MetricFlow.{u} I}

section Comap

attribute [local instance] borelOf

/-- **Pull-back of a chart density along a local isometry into the chart** (CP-M.1). Let
`φ_t^* ν = f dg'_t` at a chart time `t`, and let `χ : N → M'` be an injective local
diffeomorphism with `χ^* g'_t = g`. Then `(φ_t ∘ χ)^* ν = (f ∘ χ) dg`: the local identities
`exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn`, glued over the σ-compact `N`. -/
theorem comap_slice_comp_eq_withDensity (φ : F.RegularChart)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {χ : N → φ.Carrier}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 φ.dim) ∞ χ) (hinj : Function.Injective χ)
    {t : ℝ} (ht : t ∈ φ.times)
    (hmetric : ∀ p (a b : TangentSpace 𝓘(ℝ, E) p),
      (φ.metric t).inner (χ p) (mfderiv 𝓘(ℝ, E) (𝓡 φ.dim) χ p a)
        (mfderiv 𝓘(ℝ, E) (𝓡 φ.dim) χ p b) = g.inner p a b)
    (ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)) {f : φ.Carrier → ℝ≥0∞} (hf : Measurable f)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity f) :
    Measure.comap (fun p => φ.slice ⟨t, ht⟩ (χ p)) ν =
      (riemannianVolumeMeasure 𝓘(ℝ, E) N g).withDensity (f ∘ χ) := by
  have := borelSpace_borelOf N
  have := borelSpace_borelOf φ.Carrier
  have h₁ : MeasurableEmbedding (fun p => φ.slice ⟨t, ht⟩ (χ p)) :=
    measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
      ((φ.continuous_slice _).comp hχ.contMDiff.continuous) ((φ.injective_slice _).comp hinj)
  refine RicciFlow.Geometry.Measure.eq_withDensity_of_forall_mem_nhds_restrict_eq fun p => ?_
  obtain ⟨S, -, hS, hpS, hSeq⟩ :=
    RicciFlow.Geometry.Measure.exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn g
      (φ.metric t) isOpen_univ (hχ.isLocalDiffeomorphOn univ) (fun a _ v w => hmetric a v w) ν h₁
      (φ.measurableEmbedding_slice_of_sigmaCompact ht) (fun _ _ => rfl) hf hν (mem_univ p)
  exact ⟨S, hS.mem_nhds hpS, hS.measurableSet, hSeq⟩

end Comap

end Bamler.MetricFlow.RegularChart

namespace Bamler.MetricFlow.SmoothConvergence

/-! ### Functions on a chart, read on the base ball -/

namespace ChartFlow

variable {d n : ℕ}

/-- **A function on a chart, read on the base ball**: for `v : ℝ → M' → ℝ` on the carrier of the
chart flow `c` and the base ball `B_{g(t)}(y, r)` of its transport `c.castDim h`, the function
`(σ, x) ↦ v(σ + t, x)` (through `uncast`), `t` the base time of `c`. These are the functions `u_i`
of the local flow limits of chart flows. -/
def ballFun (c : ChartFlow.{u} d) (h : d = n) (r : ℝ) (v : ℝ → c.Carrier → ℝ) :
    ℝ → baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r → ℝ :=
  fun σ x => v (σ + c.time) (c.uncast h x.val)

/-- `ballFun` at a stage `σ` with `σ + t = s` is `v` at the chart time `s`. -/
theorem ballFun_of_add_eq (c : ChartFlow.{u} d) (h : d = n) (r : ℝ) (v : ℝ → c.Carrier → ℝ)
    {σ s : ℝ} (hs : σ + c.time = s)
    (x : baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r) :
    c.ballFun h r v σ x = v s (c.uncast h x.val) := by
  subst hs
  rfl

end ChartFlow

/-! ### The flows of a local flow limit of chart flows -/

namespace ChartFlowLimit

variable {n : ℕ} {c : ℕ → ChartFlow.{u} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}

/-- **IC-45's hypothesis `hS` for a local flow limit of chart flows**: the restricted shifted
flows of the chart flows with the bounds of Definition 9.20 are DifferentialGeometry solutions on
`[-r², r²]` (`isSolutionOn_ballSolution`). -/
theorem isSolutionOn_toSolutionOn (hb : ∀ i, (c i).Bounds r α) (L : ChartFlowLimit c hr r₁ R₁)
    (k : ℕ) :
    IsSolutionOn (toSolutionOn
      ((ballSolution (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r (r ^ 2)
        (pow_pos hr 2)).base.metric)
      (RealTimeInterval.closed (-(r ^ 2)) (r ^ 2) (neg_le_self (sq_nonneg r)))) :=
  isSolutionOn_ballSolution (pow_pos hr 2) (hb (L.sub k)).isRicciFlowOn

/-- **IC-45's hypothesis `hslab`** for a local flow limit of chart flows: the closed convergence
window `[(-r² + r²/3)/2, r²/3]` lies in `[-r², r²]`. -/
theorem Icc_window_subset_carrier (r : ℝ) :
    Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ⊆
      (RealTimeInterval.closed (-(r ^ 2)) (r ^ 2) (neg_le_self (sq_nonneg r))).carrier :=
  fun _ hσ => ⟨by nlinarith [hσ.1, sq_nonneg r], by nlinarith [hσ.2, sq_nonneg r]⟩

/-- **IC-45's hypothesis `hreg`** for a local flow limit of chart flows: the open convergence
window lies in `(-r², r²)`. -/
theorem Ioo_window_subset_regular (r : ℝ) :
    Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ⊆
      (RealTimeInterval.closed (-(r ^ 2)) (r ^ 2) (neg_le_self (sq_nonneg r))).regular := by
  intro σ hσ
  rcases eq_or_lt_of_le (sq_nonneg r) with h0 | h0
  · exact absurd (hσ.1.trans hσ.2) (by rw [← h0]; norm_num)
  · exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩

end ChartFlowLimit

namespace Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-! ### The chart densities -/

/-- **The chart window lies in the pair's times**: `(t_k - r², t_k + r²) ⊆ I^{φ₀ k}` when
`[t_k - r², t_k + r²]` lies in the open times of the chart `ψ k`. -/
theorem Ioo_subset_times_of_window {r : ℝ} {φ₀ : ℕ → ℕ}
    {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} (tk : ℕ → ℝ)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes) (k : ℕ) :
    Ioo (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (P (some (φ₀ k))).times :=
  fun _ hσ => (ψ k).times_subset (hwk k (Ioo_subset_Icc_self hσ)).1

/-- **The chart densities of the pairs' conjugate flows** `u_i(σ, x) = v^{ψ_i}(σ + t_i, x)`: the
density (FB-8's `chartConjugateDensity`) in the chart `ψ_i` of the distinguished conjugate heat
flow of `X^{φ₀ i}`, restricted to the open chart window `J_i = (t_i - r², t_i + r²)`, read on the
base ball through `uncast`. -/
def chartFlowDensity {n : ℕ} {r : ℝ} {φ₀ : ℕ → ℕ}
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ)
    (hwk : ∀ k, Icc (tk k - r ^ 2) (tk k + r ^ 2) ⊆ (ψ k).openTimes) (i : ℕ) :
    ℝ → baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r → ℝ :=
  ((ψ i).toChartFlow (yk i) (tk i)).ballFun (hn i) r
    ((ψ i).chartConjugateDensity (Ioo_subset_times_of_window tk hwk i) ordConnected_Ioo
      ((P (some (φ₀ i))).conjugate.restrict (P (some (φ₀ i))).flow
        (Ioo_subset_times_of_window tk hwk i)))

/-- **The chart densities of a family of conjugate heat flows** (flow-generic): for conjugate
heat flows `μ m` of `X^m` over order-connected `Jm m`, indexed by the pair index `m`, the density
`u_i(σ, x) = v^{ψ_i}(σ + t_i, x)` of `μ (φ₀ i)` in the chart `ψ_i`, read on the base ball of
radius `r` through `uncast`. -/
def chartFlowDensityOf {n : ℕ} {φ₀ : ℕ → ℕ}
    (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
    (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ) (r : ℝ) {Jm : ℕ → Set ℝ}
    (hJ : ∀ m, Jm m ⊆ (P (some m)).times) (hJc : ∀ m, (Jm m).OrdConnected)
    (μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow) (i : ℕ) :
    ℝ → baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r → ℝ :=
  ((ψ i).toChartFlow (yk i) (tk i)).ballFun (hn i) r
    ((ψ i).chartConjugateDensity (hJ (φ₀ i)) (hJc (φ₀ i)) (μ (φ₀ i)))

/-! ### The stage identity in the chart data -/

section Stage

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {tk : ℕ → ℝ}

/-- **The stage identity in the chart data.** Let `L` be a local flow limit of the chart flows of
`ψ k` at the times `t_k`, `μ` a conjugate heat flow of `X^{φ₀ (L.sub k)}` over an order-connected
`J`, and `u (L.sub k)` the density of `μ` in the chart `ψ (L.sub k)` read on the base ball. At a
time `w ∈ J` of the chart interval with a later time of `J` in it, the conjugate heat measure
`μ_w` pulled back by `ψ_w ∘ toChart k` is `u_{L.sub k}(w - t, ·)` times the volume of the
pulled-back metric at the stage `w - t`: FB-8's chart identity at `w`, pulled back along the local
isometry `toChart k` (CP-M.1, `ChartFlowLimit.inner_toChart`). -/
theorem comap_slice_toChart_eq_withDensity
    (L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (tk k)).castDim (hn k)) hr r₁ R₁)
    (k : ℕ) {J : Set ℝ} (hJI : J ⊆ (P (some (φ₀ (L.sub k)))).times) (hJc : J.OrdConnected)
    (μ : ((P (some (φ₀ (L.sub k)))).flow.restrict hJI).ConjugateHeatFlow)
    (u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point r → ℝ)
    (hu : u (L.sub k) = ((ψ (L.sub k)).toChartFlow (yk (L.sub k)) (tk (L.sub k))).ballFun
      (hn (L.sub k)) r ((ψ (L.sub k)).chartConjugateDensity hJI hJc μ))
    {w : ℝ} (hwJ : w ∈ J) (hwφ : w ∈ (ψ (L.sub k)).times)
    (hlater : ∃ w', w' ∈ J ∧ w' ∈ (ψ (L.sub k)).times ∧ w < w') :
    Measure.comap (fun p => (ψ (L.sub k)).slice ⟨w, hwφ⟩ (L.toChart k p))
        (μ.probability ⟨w, hwJ⟩).toMeasure =
      (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
        (L.pullback k (w - tk (L.sub k)))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u k (w - tk (L.sub k), q.val)) := by
  have := borelSpace_borelOf (ψ (L.sub k)).Carrier
  have key := (ψ (L.sub k)).comap_slice_comp_eq_withDensity (L.pullback k (w - tk (L.sub k)))
    (L.isLocalDiffeomorph_toChart k) (L.injective_toChart k) hwφ
    (fun p a b => L.inner_toChart k (w - tk (L.sub k)) (sub_add_cancel _ _).symm p a b) _
    (ENNReal.measurable_ofReal.comp
      ((ψ (L.sub k)).continuous_chartConjugateDensity hJI hJc μ hwJ hwφ hlater).measurable)
    ((ψ (L.sub k)).comap_eq_withDensity_chartConjugateDensity hJI hJc μ hwJ hwφ hlater)
  refine key.trans (congrArg _ (funext fun q => ?_))
  have e := congrArg (fun f => ENNReal.ofReal (f (w - tk (L.sub k)) (L.domainMap k q))) hu
  exact (congrArg ENNReal.ofReal (ChartFlow.ballFun_of_add_eq _ _ _ _ (sub_add_cancel _ _)
    (L.domainMap k q))).symm.trans e.symm

end Stage

/-! ### The stage identity of a realization -/

namespace Realization

section Generic

variable {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **IC-72's hypothesis `hemb` for a smooth realization** (CP-M.2a): every slice map
`φ_{k,w} = (chart k)_w ∘ toCarrier k` is a measurable embedding for the Borel structures, as the
slice map of the chart (`RegularChart.measurableEmbedding_slice_of_sigmaCompact`) after the open
embedding `toCarrier k` (`Realization.IsSmooth.measurableEmbedding_toCarrier`). The hypothesis
`hD` is not needed: `Realization.measurableEmbedding_slice_domain` (IC-87,
`LimitMapDensityIdentity`) is hypothesis-free (R-S3 A2, R-AIR13 A3); this form is kept for its
binder shape. -/
theorem measurableEmbedding_slice_of_isSmooth {D : Realization P C J H L τ xInf xs}
    (hD : D.IsSmooth) : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw) :=
  fun k _ _ => ((D.chart k).measurableEmbedding_slice_of_sigmaCompact _).comp
    (hD.measurableEmbedding_toCarrier k)

end Generic

section Chart

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

variable {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {H : ℝ≥0} {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **IC-72's hypothesis `hemb` for a chart realization** (CP-M.2a). -/
theorem IsChartRealization.measurableEmbedding_slice (h : D.IsChartRealization ψ hn yk) :
    ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw) :=
  measurableEmbedding_slice_of_isSmooth h.isSmooth

/-- **The stage identity of a chart triple** (the `k`-th clause of IC-72's `hν`, for an
arbitrary chart triple `x = (m, φ, χ)`): at every time `w` of the window in the times of `X^m` and
of the chart `φ`, the distinguished conjugate heat measure of `X^m` at `w`, pulled back by
`φ_w ∘ χ`, is `u_{L.sub k}(w - t_k, ·)` times the volume of the pulled-back metric. -/
def StageIdentity (D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs)
    (u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).point r → ℝ) (k : ℕ)
    (x : Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier) : Prop :=
  ∀ w ∈ Ioo D.lo D.hi, ∀ (hw : w ∈ (P (some x.1)).times) (hwφ : w ∈ x.2.1.times),
    Measure.comap (fun p => x.2.1.slice ⟨w, hwφ⟩ (x.2.2 p))
        ((P (some x.1)).conjugate.probability ⟨w, hw⟩ : Measure _) =
      (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
        (L.pullback k (w - ((xs (φ₀ (L.sub k))).time : ℝ)))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u k (w - ((xs (φ₀ (L.sub k))).time : ℝ), q.val))

/-- **The stage identity of a chart triple for a family of conjugate heat flows**
(flow-generic): for conjugate heat flows `μ m` of `X^m` over `Jm m`, at every time `w` of the
window in `Jm m` and in the times of the chart `φ`, with a later time in both, the measure
`(μ m)_w` pulled back by `φ_w ∘ χ` is `u_{L.sub k}(w - t_k, ·)` times the volume of the
pulled-back metric. -/
def StageIdentityOf (D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs)
    {Jm : ℕ → Set ℝ} (hJ : ∀ m, Jm m ⊆ (P (some m)).times)
    (μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow)
    (u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).point r → ℝ) (k : ℕ)
    (x : Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier) : Prop :=
  ∀ w ∈ Ioo D.lo D.hi, ∀ (hwJ : w ∈ Jm x.1) (hwφ : w ∈ x.2.1.times),
    (∃ w', w' ∈ Jm x.1 ∧ w' ∈ x.2.1.times ∧ w < w') →
    Measure.comap (fun p => x.2.1.slice ⟨w, hwφ⟩ (x.2.2 p))
        ((μ x.1).probability ⟨w, hwJ⟩).toMeasure =
      (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
        (L.pullback k (w - ((xs (φ₀ (L.sub k))).time : ℝ)))).withDensity
        fun q => ENNReal.ofReal (L.pullbackFun u k (w - ((xs (φ₀ (L.sub k))).time : ℝ), q.val))

/-- **The stage identity of the chart data, for the pairs' conjugate flows** (CP-M.2b core): the
chart triple `(φ₀ (L.sub k), ψ (L.sub k), toChart k)` satisfies the stage identity of
`chartFlowDensity`. The window of `D` places `w` in the chart window `(t - r², t + r²)`, and
`[t - r², t + r²]` supplies a later time (`comap_slice_toChart_eq_withDensity`). -/
theorem stageIdentity_chart
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) (k : ℕ) :
    D.StageIdentity (chartFlowDensity ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hwk)
      k ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩ := by
  intro w hwD _ hwφ
  have hwin := D.window k w hwD
  dsimp only at hwin
  obtain ⟨h1, h2⟩ := hwin
  have hr2 := sq_nonneg r
  have hwJ : w ∈ Ioo (((xs (φ₀ (L.sub k))).time : ℝ) - r ^ 2)
      ((xs (φ₀ (L.sub k))).time + r ^ 2) := ⟨by linarith, by linarith⟩
  have hw' : (w + (((xs (φ₀ (L.sub k))).time : ℝ) + r ^ 2)) / 2 ∈
      Ioo (((xs (φ₀ (L.sub k))).time : ℝ) - r ^ 2) ((xs (φ₀ (L.sub k))).time + r ^ 2) :=
    ⟨by linarith [hwJ.1], by linarith [hwJ.2]⟩
  exact comap_slice_toChart_eq_withDensity L k (Ioo_subset_times_of_window _ hwk (L.sub k))
    ordConnected_Ioo
    ((P (some (φ₀ (L.sub k)))).conjugate.restrict (P (some (φ₀ (L.sub k)))).flow
      (Ioo_subset_times_of_window _ hwk (L.sub k)))
    (chartFlowDensity ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hwk) rfl hwJ hwφ
    ⟨_, hw', (hwk (L.sub k) (Ioo_subset_Icc_self hw')).1, by linarith [hwJ.2]⟩

/-- **The stage identity of the chart data, for a family of conjugate heat flows**
(flow-generic): the chart triple `(φ₀ (L.sub k), ψ (L.sub k), toChart k)` satisfies the stage
identity of `chartFlowDensityOf`. -/
theorem stageIdentity_chart_of {Jm : ℕ → Set ℝ} (hJ : ∀ m, Jm m ⊆ (P (some m)).times)
    (hJc : ∀ m, (Jm m).OrdConnected)
    (μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow) (k : ℕ) :
    D.StageIdentityOf hJ μ
      (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) r hJ hJc μ)
      k ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩ :=
  fun _ _ hwJ hwφ hlater =>
    comap_slice_toChart_eq_withDensity L k (hJ _) (hJc _) (μ _) _ rfl hwJ hwφ hlater

/-- **IC-72's hypothesis `hν` from the stage identity of the chart data**: if the chart triples
of the chart data satisfy the stage identity of `u`, then so do those of the chart realization
`D` (transport along `chartTriple_eq`), which is IC-72's binder `hν` for `u`. -/
theorem IsChartRealization.comap_slice_eq_withDensity_of_stageIdentity
    (h : D.IsChartRealization ψ hn yk)
    {u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).point r → ℝ}
    (hchart : ∀ k, D.StageIdentity u k ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩) :
    ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k)))).withDensity
          fun q => ENNReal.ofReal
            (L.pullbackFun u k (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k), q.val)) := by
  intro k w hw
  have key := hchart k
  rw [← h.chartTriple_eq k] at key
  exact key w hw (D.times_some k hw) (D.window_openTimes k (Ioo_subset_Icc_self hw)).1

/-- **IC-72's hypothesis `hν` for a chart realization** (CP-M.2b), in its exact binder form with
`τ = t(x_{φ₀ ·})` and `u = chartFlowDensity`. -/
theorem IsChartRealization.comap_slice_eq_withDensity (h : D.IsChartRealization ψ hn yk)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - r ^ 2) ((xs (φ₀ k)).time + r ^ 2) ⊆
      (ψ k).openTimes) :
    ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun
            (chartFlowDensity ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) hwk) k
            (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k), q.val)) :=
  h.comap_slice_eq_withDensity_of_stageIdentity fun k => stageIdentity_chart hwk k

/-- **The stage identity of a chart realization from that of the chart data**, flow-generic:
transport of `StageIdentityOf` along `chartTriple_eq`, at the times `w` of the window in
`Jm (idx k)` with a later time of `Jm (idx k)` in the chart interval. -/
theorem IsChartRealization.comap_slice_eq_withDensity_of_stageIdentityOf
    (h : D.IsChartRealization ψ hn yk) {Jm : ℕ → Set ℝ} {hJ : ∀ m, Jm m ⊆ (P (some m)).times}
    {μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow}
    {u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).point r → ℝ}
    (hchart : ∀ k, D.StageIdentityOf hJ μ u k ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩) :
    ∀ k w (hw : w ∈ Ioo D.lo D.hi) (hwJ : w ∈ Jm (D.idx k)),
      (∃ w', w' ∈ Jm (D.idx k) ∧ w' ∈ (D.chart k).times ∧ w < w') →
      ((μ (D.idx k)).probability ⟨w, hwJ⟩).toMeasure.comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k)))).withDensity
          fun q => ENNReal.ofReal
            (L.pullbackFun u k (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k), q.val)) := by
  intro k w hw hwJ hlater
  have key := hchart k
  rw [← h.chartTriple_eq k] at key
  exact key w hw hwJ (D.window_openTimes k (Ioo_subset_Icc_self hw)).1 hlater

/-- **The stage identity of a chart realization for a family of conjugate heat flows**
(flow-generic CP-M.2b): at every time `w` of the window in `Jm (idx k)` with a later time of
`Jm (idx k)` in the chart interval, `φ_{k,w}^* (μ (idx k))_w = u_{L.sub k}(w - t_k, φ_k(·)) dg'`
with `u = chartFlowDensityOf`. -/
theorem IsChartRealization.comap_slice_eq_withDensity_chartFlowDensityOf
    (h : D.IsChartRealization ψ hn yk) {Jm : ℕ → Set ℝ} (hJ : ∀ m, Jm m ⊆ (P (some m)).times)
    (hJc : ∀ m, (Jm m).OrdConnected)
    (μ : ∀ m, ((P (some m)).flow.restrict (hJ m)).ConjugateHeatFlow) :
    ∀ k w (hw : w ∈ Ioo D.lo D.hi) (hwJ : w ∈ Jm (D.idx k)),
      (∃ w', w' ∈ Jm (D.idx k) ∧ w' ∈ (D.chart k).times ∧ w < w') →
      ((μ (D.idx k)).probability ⟨w, hwJ⟩).toMeasure.comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L.domain
          (L.pullback k (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun
            (chartFlowDensityOf ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) r hJ hJc μ) k
            (w - (fun k => ((xs (φ₀ k)).time : ℝ)) (L.sub k), q.val)) :=
  h.comap_slice_eq_withDensity_of_stageIdentityOf fun k => stageIdentity_chart_of hJ hJc μ k

end Chart

end Realization

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence
