/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStageDensity

/-!
# Chart densities of an arbitrary conjugate heat flow (Claim 9.24.1(c), chart level)

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252; its proof for conjugate heat kernels, l.6257–6261, writes `dμ̃_{i,t} = ṽ_i dg_i`
and extracts a smooth limit of `ṽ_i ∘ ψ′_i` by local derivative estimates). Lane B4c (kernel
path), step B4c.0 of scout S-924C's plan (refining S-924B §2 "B4", step 4).

The density limit `v′` of the parabolic stage (`ParabolicStageDensity`) is built from the canonical
density `nonterminalDensity` of the distinguished conjugate heat flow. Claim 9.24.1(c) needs the
same engine for a conjugate heat flow `μ` over `I' ∩ (-∞, T)` given only through a nonnegative
chart density `v` (`IsChartDensityBefore F T μ v`, the density hypothesis of Theorem 9.21(f) in the
atlas form). This file supplies the chart-level inputs.

## Main results

- `IsChartDensityBefore.max_zero` (B4c.0a): positive-part replacement keeps the property (the
  predicate pins only `max v 0`, S-924C finding 2).
- `RegularChart.pullFun_eq_chartConjugateDensity_of_isChartDensityBefore` (B4c.0b): a nonnegative
  chart density before `T`, read in a regular chart at a relatively interior time with a later
  chart time before `T`, is the chart density of Definition 9.11 (5).
- `ParabolicStage.pullFun_spec_of_isChartDensityBefore` (B4c.0c): the hypotheses of the density
  engine on a window ending no later than `T` (smooth, `□* v = 0`, mass at most `1`).
- `RegularChart.continuousAt_pullFun_of_isChartDensityBefore` (B4c.0d): joint continuity at the
  interior chart times before `T`.
- `ParabolicStage.pullFun_eq_of_isChartDensityBefore_of_dim_eq_zero`,
  `ParabolicStage.ofReal_pullFun_mul_volume_le_one_of_isChartDensityBefore`: the dimension-`0`
  analogues (constant in time; density times the volume of a point at most `1`).

The proofs are those of the `nonterminalDensity` versions (`ParabolicStageDensity`,
`ConvergenceChartLocalIdentificationGeneric`) with B4c.0b in place of the chart identity of the
canonical density. V-9 (the project notes, Claims 2 and 4(f)): only
interior chart times before `T` are used.

## Labels

All results are **P** from their hypotheses (plan: S-924C §1.1, B4c.0, on S-924B's B4 plan). No C,
no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I' : Set ℝ} {F : MetricFlow.{u} I'}

/-- **B4c.0a: positive-part replacement keeps `IsChartDensityBefore`** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6250–6252, 6259; S-924C finding 2 on S-924B's B4 plan): the predicate pins
only `ofReal ∘ v = ofReal ∘ max v 0`, so `max v 0` is again a chart density before `t₀`, and every
Claim 9.24.1(c) statement may assume `v ≥ 0`. V-9 (Claim 4(f)): densities are pinned only before
`t₀`. -/
theorem IsChartDensityBefore.max_zero {t₀ : ℝ}
    {μ : (F.restrict (inter_subset_left : I' ∩ Iio t₀ ⊆ I')).ConjugateHeatFlow}
    {v : F.SpaceTime → ℝ} (hv : IsChartDensityBefore F t₀ μ v) :
    IsChartDensityBefore F t₀ μ (fun z => max (v z) 0) := by
  intro φ s hs hs₀
  obtain ⟨hc, hm⟩ := hv φ s hs hs₀
  refine ⟨hc.max continuous_const, hm.trans ?_⟩
  congr 1
  funext y
  dsimp only
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact (max_eq_left zero_le).symm

/-- **B4c.0b: a nonnegative chart density before `T` is the chart density of Definition 9.11 (5)**
(Theorem 9.24, Claim 9.24.1(c), TeX l.6259, `dμ̃_{i,t} = ṽ_i dg_i`; S-924C step B4c.0 on S-924B's
B4 plan): at a relatively interior chart time `s` with a later chart time `s' < T`, the read-out
`v(φ(p, s))` equals `φ.chartConjugateDensity` of `μ` over `I' ∩ (-∞, T)`. Both are continuous
nonnegative densities of `μ_s` in `φ` (`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`);
without `v ≥ 0` only `ofReal ∘ v` would be pinned. V-9 (Claims 2, 4(f)): only at times before `T`
with a later chart time. -/
theorem RegularChart.pullFun_eq_chartConjugateDensity_of_isChartDensityBefore
    (hI : I'.OrdConnected) {T : ℝ}
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio T ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) (hv0 : ∀ z, 0 ≤ v z) (hv : IsChartDensityBefore F T μ v)
    (φ : F.RegularChart) {s : ℝ} (hs : s ∈ φ.openTimes)
    (hlater : ∃ s' ∈ φ.times, s < s' ∧ s' < T) (p : φ.Carrier) :
    pullFun φ id v (s, p) =
      φ.chartConjugateDensity (inter_subset_left : I' ∩ Iio T ⊆ I') (hI.inter ordConnected_Iio)
        μ s p := by
  obtain ⟨s', hs'φ, hss', hs'T⟩ := hlater
  have hsJ : s ∈ I' ∩ Iio T := ⟨φ.times_subset hs.1, hss'.trans hs'T⟩
  have hr : ∃ r, r ∈ I' ∩ Iio T ∧ r ∈ φ.times ∧ s < r :=
    ⟨s', ⟨φ.times_subset hs'φ, hs'T⟩, hs'φ, hss'⟩
  obtain ⟨hc, hm⟩ := hv φ s hs hsJ.2
  dsimp only [pullFun]
  rewrite [dite_eq_left hs.1]
  exact Bamler.MetricFlow.RegularChart.density_eq_of_slice_eq_of_sigmaCompact φ φ hs.1 hs.1 _ hc
    (φ.continuous_chartConjugateDensity _ _ μ hsJ hs.1 hr) (fun _ => hv0 _)
    (φ.chartConjugateDensity_nonneg _ _ μ hsJ hs.1 hr) hm
    (φ.comap_eq_withDensity_chartConjugateDensity _ _ μ hsJ hs.1 hr) rfl

/-- On a window of relatively interior chart times `t + (a, b)` ending no later than `T`, B4c.0b
applies at every time `t + σ`, `σ ∈ (a, b)`, with the later chart time halfway to `t + b`
(Theorem 9.24, Claim 9.24.1(c), TeX l.6259; S-924C step B4c.0 on S-924B's B4 plan). V-9
(Claims 2, 4(f)): the window ends no later than `T`. -/
private theorem pullFun_eq_chartConjugateDensity_of_window (hI : I'.OrdConnected) {T : ℝ}
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio T ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) (hv0 : ∀ z, 0 ≤ v z) (hv : IsChartDensityBefore F T μ v)
    (φ : F.RegularChart) {t a b : ℝ} (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes)
    (hbT : t + b ≤ T) {σ : ℝ} (hσ : σ ∈ Ioo a b) (p : φ.Carrier) :
    pullFun φ id v (t + σ, p) =
      φ.chartConjugateDensity (inter_subset_left : I' ∩ Iio T ⊆ I') (hI.inter ordConnected_Iio)
        μ (t + σ) p :=
  RegularChart.pullFun_eq_chartConjugateDensity_of_isChartDensityBefore hI μ v hv0 hv φ
    (hφ _ ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩)
    ⟨(t + σ + (t + b)) / 2, (hφ _ ⟨by linarith only [hσ.1, hσ.2], by linarith only [hσ.2]⟩).1,
      by linarith only [hσ.2], by linarith only [hσ.2, hbT]⟩ p

/-- **B4c.0c: the hypotheses of the density engine for an arbitrary chart density** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6259–6260, the local derivative estimates; S-924C step B4c.0 on S-924B's
B4 plan, the analogue of `ParabolicStage.pullFun_nonterminalDensity_spec`): on a window
`t + (a, b)` of relatively interior chart times ending no later than `T`, the read-out of a
nonnegative chart density before `T` is smooth on `(a, b) × M′`, solves `∂_σ u = -(Δ u - R u)` for
`G σ = g′_{t + σ}`, and has total mass at most `1`. V-9 (Claims 2, 4(f)): the window ends no later
than `T`, where the density is defined. -/
theorem ParabolicStage.pullFun_spec_of_isChartDensityBefore (hI : I'.OrdConnected) {T : ℝ}
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio T ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) (hv0 : ∀ z, 0 ≤ v z) (hv : IsChartDensityBefore F T μ v)
    (φ : F.RegularChart) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hbT : t + b ≤ T)
    (G : ℝ → SmoothRiemannianMetric (𝓡 φ.dim) φ.Carrier) (hG : ∀ σ, G σ = φ.metric (t + σ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × φ.Carrier => pullFun φ id v (t + q.1, q.2)) (Ioo a b ×ˢ univ) ∧
      (∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun σ' => pullFun φ id v (t + σ', x))
        (-(DifferentialGeometry.Geometry.Operator.laplacian
            (DifferentialGeometry.Geometry.Connection.LeviCivita (G σ)) (G σ)
            (fun z => pullFun φ id v (t + σ, z)) x -
          DifferentialGeometry.Geometry.Curvature.metricScalarAt (G σ) x *
            pullFun φ id v (t + σ, x))) σ) ∧
      ∀ σ ∈ Ioo a b, ∫⁻ x, ENNReal.ofReal (pullFun φ id v (t + σ, x))
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (G σ) ≤ ENNReal.ofReal 1 := by
  obtain rfl : G = fun σ => φ.metric (t + σ) := funext hG
  have hJ : Ioo (t + a) (t + b) ⊆ I' ∩ Iio T := fun s hs =>
    ⟨φ.times_subset (hφ s hs).1, hs.2.trans_le hbT⟩
  have hφ' : Ioo (t + a) (t + b) ⊆ φ.times := fun s hs => (hφ s hs).1
  have hst : ∀ σ ∈ Ioo a b, t + σ ∈ Ioo (t + a) (t + b) := fun σ hσ =>
    ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have heq := fun σ (hσ : σ ∈ Ioo a b) p =>
    pullFun_eq_chartConjugateDensity_of_window hI μ v hv0 hv φ hφ hbT hσ p
  refine ⟨fun q hq => ?_, fun σ hσ x => ?_, fun σ hσ => ?_⟩
  · obtain ⟨c, d, hc, hd, -, hcon⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
      inter_subset_left (hI.inter ordConnected_Iio) μ hJ hφ' (hst _ hq.1)
    have hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) ∞
        (fun q : ℝ × φ.Carrier => (t + q.1, q.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    refine (((hcon.jointSmooth.contMDiffAt (prod_mem_nhds (Ioo_mem_nhds hc hd) univ_mem)).comp q
      hT.contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hq.1.1 hq.1.2) univ_mem] with q' hq'
    exact heq q'.1 hq'.1 q'.2
  · obtain ⟨c, d, hc, hd, hcd, hcon⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
      inter_subset_left (hI.inter ordConnected_Iio) μ hJ hφ' (hst σ hσ)
    have hτ : HasDerivAt (fun s => t + s) 1 σ := (hasDerivAt_id σ).const_add t
    have h1 := (((φ.isRicciFlowOn.isConjugateHeatOn_iff hcd).1 hcon).2.2.2 _ ⟨hc, hd⟩ x).comp σ hτ
    simp only [Function.comp_def, mul_one] at h1
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with σ' hσ' using heq σ' hσ' x
    · rewrite [funext (heq σ hσ), heq σ hσ x]
      rfl
  · have hl : (t + σ + (t + b)) / 2 ∈ Ioo (t + a) (t + b) :=
      ⟨by linarith only [hσ.1, hσ.2], by linarith only [hσ.2]⟩
    rewrite [ENNReal.ofReal_one]
    exact (lintegral_congr fun p => by rw [heq σ hσ p]).trans_le
      (φ.lintegral_chartConjugateDensity_le_one inter_subset_left (hI.inter ordConnected_Iio) μ
        (hJ (hst σ hσ)) (hφ' (hst σ hσ)) ⟨_, hJ hl, hφ' hl, by linarith only [hσ.2]⟩)

/-- **B4c.0d: joint continuity of an arbitrary nonnegative chart density** at the interior chart
times before `T` (Theorem 9.24, Claim 9.24.1(c), TeX l.6259–6260; S-924C step B4c.0 on S-924B's
B4 plan, the analogue of `RegularChart.continuousAt_pullFun_nonterminalDensity`, the limit side of
B4c.2). Near such a
time the chart density of Definition 9.11 (5) is a classical solution, hence jointly continuous
(`IsConjugateHeatOn.jointCont`), and it is the read-out by B4c.0b. V-9 (Claims 2, 4(f)): only
interior times before `T`. -/
theorem RegularChart.continuousAt_pullFun_of_isChartDensityBefore (hI : I'.OrdConnected) {T : ℝ}
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio T ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) (hv0 : ∀ z, 0 ≤ v z) (hv : IsChartDensityBefore F T μ v)
    (φ : F.RegularChart) {z : ℝ × φ.Carrier} (hz : z.1 ∈ interior φ.times) (hzT : z.1 < T) :
    ContinuousAt (pullFun φ id v) z := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior z.1 hz
  set δ := min ε (T - z.1) with hδdef
  have hδ : 0 < δ := lt_min hε (sub_pos.2 hzT)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδT : δ ≤ T - z.1 := min_le_right _ _
  have hW : Ioo (z.1 - δ) (z.1 + δ) ⊆ φ.times := fun s hs => interior_subset (hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hs.1, hs.2, hδε]))
  have hJ : Ioo (z.1 - δ) (z.1 + δ) ⊆ I' ∩ Iio T := fun s hs =>
    ⟨φ.times_subset (hW hs), mem_Iio.2 (by linarith only [hs.2, hδT])⟩
  have hc : z.1 - δ / 2 ∈ Ioo (z.1 - δ) (z.1 + δ) := ⟨by linarith, by linarith⟩
  have hd : z.1 + δ / 2 ∈ Ioo (z.1 - δ) (z.1 + δ) := ⟨by linarith, by linarith⟩
  have hr : z.1 + 3 * δ / 4 ∈ Ioo (z.1 - δ) (z.1 + δ) := ⟨by linarith, by linarith⟩
  have hcon := φ.isConjugateHeatOn_chartConjugateDensity inter_subset_left
    (hI.inter ordConnected_Iio) μ (hJ hc) (hW hc) (hJ hd) (hW hd)
    ⟨_, hJ hr, hW hr, by linarith⟩ (by linarith)
  have hagree : ∀ q : ℝ × φ.Carrier, q.1 ∈ Ioo (z.1 - δ / 2) (z.1 + δ / 2) →
      pullFun φ id v q = φ.chartConjugateDensity (inter_subset_left : I' ∩ Iio T ⊆ I')
        (hI.inter ordConnected_Iio) μ q.1 q.2 := by
    rintro ⟨s, y⟩ hs
    have hsW : s ∈ Ioo (z.1 - δ) (z.1 + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact RegularChart.pullFun_eq_chartConjugateDensity_of_isChartDensityBefore hI μ v hv0 hv φ
      ⟨hW hsW, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hsW.1 hsW.2) hW)⟩
      ⟨_, hW hr, by linarith [hs.2], by linarith only [hδT, hδ]⟩ y
  have hnhds : Ioo (z.1 - δ / 2) (z.1 + δ / 2) ×ˢ (univ : Set φ.Carrier) ∈ 𝓝 z :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
  exact ((hcon.jointCont.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).continuousAt
    hnhds).congr (eventually_of_mem hnhds fun q hq => (hagree q hq.1).symm)

/-- **Dimension `0`: an arbitrary chart density is constant on a window** (Theorem 9.24,
Claim 9.24.1(c), TeX l.6259–6260; S-924C step B4c.0 on S-924B's B4 plan, the analogue of
`ParabolicStage.pullFun_nonterminalDensity_eq_of_dim_eq_zero`): on a window as in B4c.0c, for a
chart of dimension `0` the read-out of a nonnegative chart density before `T` does not depend on
the time, since the chart density solves `∂_t v = 0` (the Laplacian and the trace vanish). V-9
(Claims 2, 4(f)): the window ends no later than `T`. -/
theorem ParabolicStage.pullFun_eq_of_isChartDensityBefore_of_dim_eq_zero (hI : I'.OrdConnected)
    {T : ℝ} (μ : (F.restrict (inter_subset_left : I' ∩ Iio T ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) (hv0 : ∀ z, 0 ≤ v z) (hv : IsChartDensityBefore F T μ v)
    (φ : F.RegularChart) (h0 : φ.dim = 0) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hbT : t + b ≤ T) {σ σ' : ℝ}
    (hσ : σ ∈ Ioo a b) (hσ' : σ' ∈ Ioo a b) (p : φ.Carrier) :
    pullFun φ id v (t + σ, p) = pullFun φ id v (t + σ', p) := by
  have hJ : Ioo (t + a) (t + b) ⊆ I' ∩ Iio T := fun s hs =>
    ⟨φ.times_subset (hφ s hs).1, hs.2.trans_le hbT⟩
  have hd : ∀ s ∈ Ioo (t + a) (t + b), HasDerivAt (fun r => φ.chartConjugateDensity
      (inter_subset_left : I' ∩ Iio T ⊆ I') (hI.inter ordConnected_Iio) μ r p) 0 s := by
    intro s hs
    obtain ⟨c, d, hc, hd, -, hcon⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
      inter_subset_left (hI.inter ordConnected_Iio) μ hJ (fun s hs => (hφ s hs).1) hs
    simpa only [φ.sliceLaplacian_eq_zero_of_dim_eq_zero h0,
      φ.traceTimeDerivMetric_eq_zero_of_dim_eq_zero h0, neg_zero, mul_zero, zero_mul,
      sub_zero] using hcon.equation s ⟨hc, hd⟩ p
  rewrite [pullFun_eq_chartConjugateDensity_of_window hI μ v hv0 hv φ hφ hbT hσ p,
    pullFun_eq_chartConjugateDensity_of_window hI μ v hv0 hv φ hφ hbT hσ' p]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩

/-- **Dimension `0`: the density bound** (Theorem 9.24, Claim 9.24.1(c), TeX l.6259–6260; S-924C
step B4c.0 on S-924B's B4 plan, the analogue of `ParabolicStage.ofReal_pullFun_mul_volume_le_one`):
on a window as in B4c.0c, for a chart `φ` of dimension `0` and an injective local diffeomorphism
`ι : N → φ.Carrier` from a `0`-manifold with a metric `h`, the read-out of a nonnegative chart
density before `T` at `(t + σ, ι q)` times the `h`-volume of `{q}` is at most `1`. V-9
(Claims 2, 4(f)): the window ends no later than `T`. -/
theorem ParabolicStage.ofReal_pullFun_mul_volume_le_one_of_isChartDensityBefore
    (hI : I'.OrdConnected) {T : ℝ}
    (μ : (F.restrict (inter_subset_left : I' ∩ Iio T ⊆ I')).ConjugateHeatFlow)
    (v : F.SpaceTime → ℝ) (hv0 : ∀ z, 0 ≤ v z) (hv : IsChartDensityBefore F T μ v)
    (φ : F.RegularChart) (h0 : φ.dim = 0) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hbT : t + b ≤ T) {σ : ℝ}
    (hσ : σ ∈ Ioo a b) {N : Type w} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (h : SmoothRiemannianMetric (𝓡 0) N) {ι : N → φ.Carrier}
    (hι : IsLocalDiffeomorph (𝓡 0) (𝓡 φ.dim) ∞ ι) (hinj : Function.Injective ι) (q : N) :
    ENNReal.ofReal (pullFun φ id v (t + σ, ι q)) * riemannianVolumeMeasure (𝓡 0) N h {q} ≤ 1 := by
  have : Subsingleton (EuclideanSpace ℝ (Fin φ.dim)) := subsingleton_euclideanSpace_of_eq_zero h0
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
  have := borelSpace_borelOf N
  have := borelSpace_borelOf φ.Carrier
  have hs := hφ (t + σ) ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have hl := hφ ((t + σ + (t + b)) / 2) ⟨by linarith only [hσ.1, hσ.2], by linarith only [hσ.2]⟩
  have hJ : t + σ ∈ I' ∩ Iio T := ⟨φ.times_subset hs.1, mem_Iio.2 (by linarith only [hσ.2, hbT])⟩
  have hr : ∃ r, r ∈ I' ∩ Iio T ∧ r ∈ φ.times ∧ t + σ < r :=
    ⟨_, ⟨φ.times_subset hl.1, mem_Iio.2 (by linarith only [hσ.2, hbT])⟩, hl.1,
      by linarith only [hσ.2]⟩
  have hν := φ.comap_eq_withDensity_chartConjugateDensity inter_subset_left
    (hI.inter ordConnected_Iio) μ hJ hs.1 hr
  have hc := φ.comap_slice_comp_eq_withDensity h hι hinj hs.1
    (fun _ _ _ => (metric_inner_eq_zero_of_subsingleton _ _ _ _).trans
      (metric_inner_eq_zero_of_subsingleton _ _ _ _).symm) _
    (ENNReal.continuous_ofReal.comp (φ.continuous_chartConjugateDensity inter_subset_left
      (hI.inter ordConnected_Iio) μ hJ hs.1 hr)).measurable hν
  have h1 := congrArg (fun ρ => ρ {q}) hc
  simp only [withDensity_apply _ (measurableSet_singleton q), lintegral_singleton,
    Function.comp_apply] at h1
  rewrite [pullFun_eq_chartConjugateDensity_of_window hI μ v hv0 hv φ hφ hbT hσ]
  exact h1.symm.trans_le ((Measure.comap_apply_le _ _
    (measurableSet_singleton q).nullMeasurableSet).trans prob_le_one)

end Bamler.MetricFlow.SmoothConvergence
