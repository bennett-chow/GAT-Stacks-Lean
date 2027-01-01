/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofConsumers
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitZeroDim

/-!
# Lemma 9.23 in dimension `0`: the local limit and constant point masses

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`). Journal Definition 9.11 allows regular charts of dimension
`0`. The local-limit step of the proof (`exists_localFlowLimit_of_chartFlows`) runs through
DifferentialGeometry's local Hamilton compactness theorem and assumes `n ≠ 0`. This file supplies
the pieces of dimension `0` that make the assumption removable (lane L4c-1 of scout S-L4BC).

## Main results

- `SmoothConvergence.exists_localFlowLimit_of_chartFlows_zero` (**L4c-1c**): the `n = 0`
  replacement of `exists_localFlowLimit_of_chartFlows`, with the same conclusion shape, for every
  capture radius and ball radius and with no bounds: chart flows of dimension `0`, restricted to
  their base balls and shifted in time, have a local flow limit (the static point
  `LocalFlowLimit.staticPoint`).
- `SmoothConvergence.exists_localFlowLimit_of_chartFlows_all`: the conclusion of
  `exists_localFlowLimit_of_chartFlows`, with the same radii, for every dimension `n`, by a case
  split on `n`.
- `SmoothConvergence.Witness.exists_localFlowLimit_unconditional_all`: the conclusion of
  `Witness.exists_localFlowLimit_unconditional` without its hypothesis `n ≠ 0`.
- `RegularChart.metric_eq_of_dim_eq_zero`, `RegularChart.riemannianVolumeMeasure_eq_of_dim_eq_zero`:
  on a regular chart of dimension `0` the metric `g'_t`, hence the volume measure `dg'_t`, does
  not depend on `t`.
- `RegularChart.measure_slice_singleton_eq_of_dim_eq_zero`: **constant point masses.** For a
  regular chart `φ` of dimension `0`, a right-open interval `J ⊆ I'` of chart times, a conjugate
  heat flow `μ` and a chart point `q`, the mass `μ_t({φ_t(q)})` is the same at all times `t ∈ J`.
  `RegularChart.restrict_measure_slice_singleton_eq_of_dim_eq_zero` is the same statement for a
  conjugate heat flow of the restriction of the flow to `J`.

## Constant point masses

By condition (5) of Definition 9.11 (`RegularChart.conjugate`), applied to the restriction of `μ`
to `J` (`ConjugateHeatFlow.restrict`), `φ_t^* μ_t = v_t dg'_t` for `t ∈ J`, with `v` a classical
solution of `-∂_t v = Δ v + (1/2) tr(∂_t g') v` on every `[a, b] ⊆ J`. In dimension `0` the
Laplacian and the trace vanish (`RegularChart.sliceLaplacian_eq_zero_of_dim_eq_zero`,
`RegularChart.traceTimeDerivMetric_eq_zero_of_dim_eq_zero`), so `t ↦ v_t(q)` is constant on `J`
(mean value theorem). Since `φ_t` is a measurable embedding
(`RegularChart.measure_image_slice_of_sigmaCompact`),
`μ_t({φ_t(q)}) = v_t(q) vol_{g'_t}({q})`, and `vol_{g'_t}({q})` does not depend on `t` because
the metric does not.

The masses are positive when `μ_t({φ_t(q)}) ≠ 0` at one time; no positivity is claimed here. The
case `J` with a greatest element is excluded, as in condition (5).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u v

namespace SmoothConvergence

/-- **L4c-1c: the local limit of chart flows in dimension `0`.** The `n = 0` replacement of
`exists_localFlowLimit_of_chartFlows`: chart flows `c i` of dimension `0`, restricted to the base
balls `B_{g_i(t_i)}(y_i, r)` and shifted in time, `σ ↦ g_i(σ + t_i)`, have a local flow limit on
the two-sided window `[-r²/3, r²/3]`, for every capture radius `r₁` and ball radius `R₁`, with no
bounds and no volume constant: the static point (`nonempty_localFlowLimit_of_fin_zero`). -/
theorem exists_localFlowLimit_of_chartFlows_zero (c : ℕ → ChartFlow.{u} 0) {r : ℝ} (hr : 0 < r)
    (r₁ R₁ : ℝ) :
    Nonempty (LocalFlowLimit (M := fun i => baseBall (c i).metric (c i).time (c i).point r)
      (fun i => (ballSolution (c i).metric (c i).time (c i).point r (r ^ 2)
        (pow_pos hr 2)).base.metric)
      (fun i => baseBallCenter (c i).metric (c i).time (c i).point hr)
      (neg_lt_div_three (pow_pos hr 2)) r₁ R₁) :=
  nonempty_localFlowLimit_of_fin_zero _ _ _ _ _

/-- **Chart flows satisfying the bounds of Definition 9.20 have a locally smoothly convergent
subsequence, in every dimension.** The conclusion of `exists_localFlowLimit_of_chartFlows`, with
the same radii `terminalRadius n r / 8` and `3 * terminalRadius n r / 2`, without `NeZero n`: for
`n ≥ 1` it is `exists_localFlowLimit_of_chartFlows`, and for `n = 0` it is
`exists_localFlowLimit_of_chartFlows_zero`. -/
theorem exists_localFlowLimit_of_chartFlows_all {n : ℕ} (c : ℕ → ChartFlow.{u} n) {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hb : ∀ i, (c i).Bounds r α) :
    Nonempty (LocalFlowLimit (M := fun i => baseBall (c i).metric (c i).time (c i).point r)
      (fun i => (ballSolution (c i).metric (c i).time (c i).point r (r ^ 2)
        (pow_pos hr 2)).base.metric)
      (fun i => baseBallCenter (c i).metric (c i).time (c i).point hr)
      (neg_lt_div_three (pow_pos hr 2)) (terminalRadius n r / 8)
      (3 * terminalRadius n r / 2)) := by
  rcases n with _ | n
  · exact exists_localFlowLimit_of_chartFlows_zero c hr _ _
  · exact exists_localFlowLimit_of_chartFlows c hr hα hb

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **From Definition 9.20 to a local smooth limit, in every dimension.** The conclusion of
`Witness.exists_localFlowLimit_unconditional` without its hypothesis `n ≠ 0`: in the setting of
Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then
there are a dimension `n`, `r, α > 0`, a subsequence `φ₀` and regular charts of `X^{φ₀ k}` through
`x_{φ₀ k}` whose chart flows `c k` satisfy the bounds of Definition 9.20, and the chart flows
restricted to the base balls and shifted in time subconverge locally smoothly on the two-sided
window `[-r²/3, r²/3]` (`LocalFlowLimit`), by `exists_localFlowLimit_of_chartFlows_all`. -/
theorem Witness.exists_localFlowLimit_unconditional_all {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (α : ℝ), 0 < α ∧ ∃ (φ₀ : ℕ → ℕ) (c : ℕ → ChartFlow.{u} n),
      StrictMono φ₀ ∧
      (∀ k, (c k).Bounds r α ∧ ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n)
        (y : ψ.Carrier) (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          c k = (ψ.toChartFlow y (w.point (φ₀ k)).time).castDim hn) ∧
      Nonempty (LocalFlowLimit
        (M := fun k => baseBall (c k).metric (c k).time (c k).point r)
        (fun k => (ballSolution (c k).metric (c k).time (c k).point r (r ^ 2)
          (pow_pos hr 2)).base.metric)
        (fun k => baseBallCenter (c k).metric (c k).time (c k).point hr)
        (neg_lt_div_three (pow_pos hr 2)) (terminalRadius n r / 8)
        (3 * terminalRadius n r / 2)) := by
  obtain ⟨n, r, hr, α, hα, φ₀, c, hφ₀, hc, -⟩ := w.exists_localFlowLimit_unconditional hS hlt
  exact ⟨n, r, hr, α, hα, φ₀, c, hφ₀, hc,
    exists_localFlowLimit_of_chartFlows_all c hr hα fun k => (hc k).1⟩

end SmoothConvergence

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

namespace RegularChart

variable (φ : F.RegularChart)

/-- **In dimension `0` the metric of a regular chart does not depend on time**: any two metrics
on a manifold modelled on `ℝ⁰` are equal. -/
theorem metric_eq_of_dim_eq_zero (h0 : φ.dim = 0) (s t : ℝ) : φ.metric s = φ.metric t :=
  have := subsingleton_euclideanSpace_of_eq_zero h0
  metric_eq_of_subsingleton _ _

/-- **In dimension `0` the volume measure of a regular chart does not depend on time**, since the
metric does not (`metric_eq_of_dim_eq_zero`). -/
theorem riemannianVolumeMeasure_eq_of_dim_eq_zero (h0 : φ.dim = 0) (s t : ℝ) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) =
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  rw [φ.metric_eq_of_dim_eq_zero h0 s t]

/-- **Constant point masses on a `0`-dimensional chart, for a conjugate heat flow of the
restriction.** Let `φ` be a regular chart of dimension `0`, `J ⊆ I'` a right-open interval of
chart times and `μ` a conjugate heat flow of the restriction of the flow to `J`. Then for every
chart point `q` the mass `μ_t({φ_t(q)})` is the same at all times `t ∈ J`. -/
theorem restrict_measure_slice_singleton_eq_of_dim_eq_zero (h0 : φ.dim = 0) {J : Set ℝ}
    (hJ : J ⊆ φ.times) (hJc : J.OrdConnected) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (μ : (F.restrict (hJ.trans φ.times_subset)).ConjugateHeatFlow) (q : φ.Carrier) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) :
    (μ.probability ⟨s, hs⟩).toMeasure {φ.slice ⟨s, hJ hs⟩ q} =
      (μ.probability ⟨t, ht⟩).toMeasure {φ.slice ⟨t, hJ ht⟩ q} := by
  have := borelSpace_borelOf φ.Carrier
  obtain ⟨v, -, hv, hpde⟩ := φ.conjugate J hJ hJc hJr μ
  -- the mass of a chart point is `v_r(q) vol_{g'_r}({q})`
  have hmass : ∀ (r : ℝ) (hr : r ∈ J),
      (μ.probability ⟨r, hr⟩).toMeasure {φ.slice ⟨r, hJ hr⟩ q} =
      ENNReal.ofReal (v r q) * riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric r) {q} := by
    intro r hr
    have h := measure_image_slice_of_sigmaCompact (hJ hr) (hv r hr) (measurableSet_singleton q)
    rw [image_singleton, lintegral_singleton] at h
    exact h
  -- `r ↦ v_r(q)` is constant on `J`
  have hconst : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → v a q = v b q := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    have hpd := hpde a ha b hb hab
    have hcont : ContinuousOn (fun r => v r q) (Icc a b) :=
      hpd.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, mem_univ q⟩
    have hderiv : ∀ r ∈ Ioo a b, HasDerivAt (fun r => v r q) 0 r := by
      intro r hr
      have h := hpd.equation r hr q
      rw [φ.sliceLaplacian_eq_zero_of_dim_eq_zero h0,
        φ.traceTimeDerivMetric_eq_zero_of_dim_eq_zero h0] at h
      simpa only [neg_zero, mul_zero, zero_mul, sub_zero] using h
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun r => v r q) (fun _ => 0) hlt hcont
      hderiv
    rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hc
    exact (hc.resolve_right (sub_ne_zero.2 hlt.ne')).symm
  rw [hmass s hs, hmass t ht, φ.metric_eq_of_dim_eq_zero h0 s t]
  rcases le_total s t with hst | hts
  · rw [hconst s hs t ht hst]
  · rw [hconst t ht s hs hts]

/-- **Constant point masses on a `0`-dimensional chart.** Let `φ` be a regular chart of dimension
`0`, `J ⊆ I'` a right-open interval of chart times (no greatest element) and `μ` a conjugate heat
flow. Then for every chart point `q` the mass `t ↦ μ_t({φ_t(q)})` is constant on `J`. The proof
applies `restrict_measure_slice_singleton_eq_of_dim_eq_zero` to the restriction of `μ` to `J`
(`ConjugateHeatFlow.restrict`). -/
theorem measure_slice_singleton_eq_of_dim_eq_zero (h0 : φ.dim = 0) {J : Set ℝ}
    (hJ : J ⊆ φ.times) (hJc : J.OrdConnected) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t)
    (μ : F.ConjugateHeatFlow) (q : φ.Carrier) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    (μ.probability ⟨s, φ.times_subset (hJ hs)⟩ : Measure (F.Slice ⟨s, φ.times_subset (hJ hs)⟩))
        {φ.slice ⟨s, hJ hs⟩ q} =
      (μ.probability ⟨t, φ.times_subset (hJ ht)⟩ :
        Measure (F.Slice ⟨t, φ.times_subset (hJ ht)⟩)) {φ.slice ⟨t, hJ ht⟩ q} :=
  φ.restrict_measure_slice_singleton_eq_of_dim_eq_zero h0 hJ hJc hJr
    (μ.restrict F (hJ.trans φ.times_subset)) q hs ht

end RegularChart

end Bamler.MetricFlow

end
