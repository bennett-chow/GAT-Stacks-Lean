/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStageExists
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicDensitySlab
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-!
# The density limit `v′` on the parabolic stage of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24, TeX l.6242:
after passing to a further subsequence, the densities `v^i` of the conjugate heat flows `μ^i`, read
through the maps `ψ′_i` of the stage, converge in `C^∞_loc` on `(a, b) × P′` to a smooth `v′ ≥ 0`
solving the conjugate heat equation of the limit flow. Step B1.4 of scout S-924B's plan (lane
B1R).

## Main results

- `ParabolicStage.pullFun_nonterminalDensity_eq`, `ParabolicStage.pullFun_nonterminalDensity_spec`:
  on a window of relatively interior chart times with a later time, the canonical density
  `nonterminalDensity` read in a regular chart is the chart density of Definition 9.11 (5)
  (risk R3), hence smooth, a solution of `□* v = 0` and of mass at most `1`.
- `ParabolicStage.exists_density_limit_of_eq_ofLocalFlowLimit`: the density limit for every stage
  built by `ParabolicStage.ofLocalFlowLimit` (B1.3).
- `exists_parabolicStage_density_limit`: **the corrected B1.4**: a stage together with its density
  limit exists, under the hypotheses of `exists_parabolicStage`.

## Deviation from S-924B's probe

The probe's `ParabolicStage.exists_density_limit` quantifies over an arbitrary stage. The fields of
`ParabolicStage` record only the spatial convergence of the stage metrics, not the local flow limit
that the library's density engine
(`LocalFlowLimit.exists_density_smooth_limit_of_subset_of_total_mass`) consumes. The corrected
statement `exists_parabolicStage_density_limit` has the hypotheses of `exists_parabolicStage` and
asserts a stage with the probe's conclusion (see the project notes).

## Proof

For dimension `m > 0` the engine applies to the local flow limit of the stage, with the window
`[a, b] ⊆ (a₂, b₂)` and the total mass bound `1`. In dimension `0` the engine does not apply; the
domain of the limit is a point, the chart densities are constant in time (the Laplacian and the
trace vanish), bounded by `vol{q}⁻¹` for the volume of the point `q` in the limit metric (pulled
back along the stage maps, `RegularChart.comap_slice_comp_eq_withDensity`), and a convergent
subsequence of the constants gives `v′`.

## Labels

All results are **P** from their hypotheses. No C, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

attribute [local instance] borelOf

/-- **`C^∞_loc` convergence of functions that are constant on an open set** (Theorem 9.24,
TeX l.6242, the density limit in dimension `0`; S-924B's step B1.4): if `f k = c k` on an open
`S` and `c k → c₀`, then `f k → c₀` in the sense of `CInfLocConvergesOn`. The derivatives of
positive order of a constant vanish. -/
theorem ParabolicStage.cInfLocConvergesOn_of_eqOn_const {n : ℕ} {M : Type w}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S : Set (ℝ × M)}
    (hS : IsOpen S) {f : ℕ → ℝ × M → ℝ} {c : ℕ → ℝ} {c₀ : ℝ} (hf : ∀ k, ∀ z ∈ S, f k z = c k)
    (hc : Tendsto c atTop (𝓝 c₀)) : CInfLocConvergesOn (n := n) S f fun _ => c₀ := by
  have hu : TendstoUniformlyOn f (fun _ => c₀) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with k hk z hz
    rw [hf k z hz, dist_comm]
    exact hk
  refine ⟨hu.tendstoLocallyUniformlyOn, fun e he => ?_⟩
  refine MapCInfConvergenceOnCompacts.congr (Φ := fun k _ => c k) ?_
    (he.continuousOn.isOpen_inter_preimage e.open_target hS) (fun k z hz => hf k _ hz.2)
    fun _ _ => rfl
  intro K _ _ p ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc ε hε
  refine ⟨N, fun k hk r _ x _ => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [mapDerivNorm, norm_iteratedFDeriv_zero, ← dist_eq_norm]
    exact (hN k hk).le
  · simp only [mapDerivNorm, iteratedFDeriv_const_of_ne hr.ne', Pi.zero_apply, norm_zero]
    exact hε.le

section Chart

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The canonical density read in a regular chart is nonnegative (Theorem 9.24, TeX l.6242).
Step B1.4 of S-924B. -/
theorem ParabolicStage.pullFun_nonterminalDensity_nonneg (hI : I.OrdConnected)
    (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {M : Type w} (ι : M → φ.Carrier)
    (z : ℝ × M) : 0 ≤ pullFun φ ι (nonterminalDensity hI μ) z := by
  unfold pullFun
  split_ifs
  exacts [nonterminalDensity_nonneg hI μ _, le_rfl]

/-- **The canonical density is the chart density on a window** (Theorem 9.24, TeX l.6242; risk R3
of S-924B): if every time of `t + (a, b)` is a relatively interior time of the chart `φ` and
`t + b` is a time of the flow, then at `t + σ`, `σ ∈ (a, b)`, `nonterminalDensity` read in `φ` is
the chart density of Definition 9.11 (5) for `μ` restricted to the non-terminal times
(`regularPartConjugateDensity_toSpaceTime_eq_of_lt`, with the later time `t + b`). -/
theorem ParabolicStage.pullFun_nonterminalDensity_eq (hI : I.OrdConnected)
    (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hb : t + b ∈ I) {σ : ℝ}
    (hσ : σ ∈ Ioo a b) (p : φ.Carrier) :
    pullFun φ id (nonterminalDensity hI μ) (t + σ, p) =
      φ.chartConjugateDensity nonterminalTimes_subset (ordConnected_nonterminalTimes hI)
        (μ.restrict F nonterminalTimes_subset) (t + σ) p := by
  have hs := hφ (t + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hm : (t + σ + (t + b)) / 2 ∈ I :=
    hI.out (φ.times_subset hs.1) hb ⟨by linarith [hσ.2], by linarith [hσ.2]⟩
  dsimp only [pullFun]
  rewrite [dite_eq_left hs.1]
  exact regularPartConjugateDensity_toSpaceTime_eq_of_lt nonterminalTimes_subset
    (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset) φ hs
    ⟨φ.times_subset hs.1, _, hb, by linarith [hσ.2]⟩ ⟨hm, _, hb, by linarith [hσ.2]⟩
    (by linarith [hσ.2]) p

/-- **The hypotheses of the density engine for the canonical density** (Theorem 9.24, TeX l.6242;
S-924B's step B1.4): on a window as in `pullFun_nonterminalDensity_eq`, the canonical density read
in `φ` at the times `t + σ` is smooth on `(a, b) × M′`, solves `∂_σ u = -(Δ u - R u)` for the
time-shifted chart flow `G σ = g′_{t + σ}`, and has total mass at most `1` (the chart density of
Definition 9.11 (5) solves `□* v = 0` by `IsRicciFlowOn.isConjugateHeatOn_iff`). -/
theorem ParabolicStage.pullFun_nonterminalDensity_spec (hI : I.OrdConnected)
    (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hb : t + b ∈ I)
    (G : ℝ → SmoothRiemannianMetric (𝓡 φ.dim) φ.Carrier) (hG : ∀ σ, G σ = φ.metric (t + σ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × φ.Carrier => pullFun φ id (nonterminalDensity hI μ) (t + q.1, q.2))
        (Ioo a b ×ˢ univ) ∧
      (∀ σ ∈ Ioo a b, ∀ x, HasDerivAt
        (fun σ' => pullFun φ id (nonterminalDensity hI μ) (t + σ', x))
        (-(laplacian (LeviCivita (G σ)) (G σ)
            (fun z => pullFun φ id (nonterminalDensity hI μ) (t + σ, z)) x -
          metricScalarAt (G σ) x * pullFun φ id (nonterminalDensity hI μ) (t + σ, x))) σ) ∧
      ∀ σ ∈ Ioo a b, ∫⁻ x, ENNReal.ofReal (pullFun φ id (nonterminalDensity hI μ) (t + σ, x))
        ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (G σ) ≤ ENNReal.ofReal 1 := by
  obtain rfl : G = fun σ => φ.metric (t + σ) := funext hG
  have hJ : Ioo (t + a) (t + b) ⊆ nonterminalTimes I := fun s hs =>
    ⟨φ.times_subset (hφ s hs).1, t + b, hb, hs.2⟩
  have hφ' : Ioo (t + a) (t + b) ⊆ φ.times := fun s hs => (hφ s hs).1
  have hst : ∀ σ ∈ Ioo a b, t + σ ∈ Ioo (t + a) (t + b) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have heq := fun σ (hσ : σ ∈ Ioo a b) p =>
    ParabolicStage.pullFun_nonterminalDensity_eq hI μ φ hφ hb hσ p
  refine ⟨fun q hq => ?_, fun σ hσ x => ?_, fun σ hσ => ?_⟩
  · obtain ⟨c, d, hc, hd, -, hcon⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
      nonterminalTimes_subset (ordConnected_nonterminalTimes hI) (μ.restrict F
        nonterminalTimes_subset) hJ hφ' (hst _ hq.1)
    have hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) ∞
        (fun q : ℝ × φ.Carrier => (t + q.1, q.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    refine (((hcon.jointSmooth.contMDiffAt (prod_mem_nhds (Ioo_mem_nhds hc hd) univ_mem)).comp q
      hT.contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hq.1.1 hq.1.2) univ_mem] with q' hq'
    exact heq q'.1 hq'.1 q'.2
  · obtain ⟨c, d, hc, hd, hcd, hcon⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
      nonterminalTimes_subset (ordConnected_nonterminalTimes hI) (μ.restrict F
        nonterminalTimes_subset) hJ hφ' (hst σ hσ)
    have hτ : HasDerivAt (fun s => t + s) 1 σ := (hasDerivAt_id σ).const_add t
    have h1 := (((φ.isRicciFlowOn.isConjugateHeatOn_iff hcd).1 hcon).2.2.2 _ ⟨hc, hd⟩ x).comp σ hτ
    simp only [Function.comp_def, mul_one] at h1
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with σ' hσ' using heq σ' hσ' x
    · rewrite [show (fun z => pullFun φ id (nonterminalDensity hI μ) (t + σ, z)) = _ from
        funext (heq σ hσ), heq σ hσ x]
      rfl
  · have hl : (t + σ + (t + b)) / 2 ∈ Ioo (t + a) (t + b) :=
      ⟨by linarith [hσ.1, hσ.2], by linarith [hσ.2]⟩
    rewrite [ENNReal.ofReal_one]
    exact (lintegral_congr fun p => by rw [heq σ hσ p]).trans_le
      (φ.lintegral_chartConjugateDensity_le_one nonterminalTimes_subset
        (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset)
        (hJ (hst σ hσ)) (hφ' (hst σ hσ)) ⟨_, hJ hl, hφ' hl, by linarith [hσ.2]⟩)

/-- **In dimension `0` the canonical density is constant on a window** (Theorem 9.24, TeX l.6242;
S-924B's step B1.4 for `m = 0`): the chart density solves `∂_t v = 0`, since the Laplacian and the
trace `tr(∂_t g′)` vanish (`sliceLaplacian_eq_zero_of_dim_eq_zero`,
`traceTimeDerivMetric_eq_zero_of_dim_eq_zero`). -/
theorem ParabolicStage.pullFun_nonterminalDensity_eq_of_dim_eq_zero (hI : I.OrdConnected)
    (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) (h0 : φ.dim = 0) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hb : t + b ∈ I) {σ σ' : ℝ}
    (hσ : σ ∈ Ioo a b) (hσ' : σ' ∈ Ioo a b) (p : φ.Carrier) :
    pullFun φ id (nonterminalDensity hI μ) (t + σ, p) =
      pullFun φ id (nonterminalDensity hI μ) (t + σ', p) := by
  have hJ : Ioo (t + a) (t + b) ⊆ nonterminalTimes I := fun s hs =>
    ⟨φ.times_subset (hφ s hs).1, t + b, hb, hs.2⟩
  have hd : ∀ s ∈ Ioo (t + a) (t + b), HasDerivAt (fun r => φ.chartConjugateDensity
      nonterminalTimes_subset (ordConnected_nonterminalTimes hI)
      (μ.restrict F nonterminalTimes_subset) r p) 0 s := by
    intro s hs
    obtain ⟨c, d, hc, hd, -, hcon⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
      nonterminalTimes_subset (ordConnected_nonterminalTimes hI) (μ.restrict F
        nonterminalTimes_subset) hJ (fun s hs => (hφ s hs).1) hs
    simpa only [φ.sliceLaplacian_eq_zero_of_dim_eq_zero h0,
      φ.traceTimeDerivMetric_eq_zero_of_dim_eq_zero h0, neg_zero, mul_zero, zero_mul,
      sub_zero] using hcon.equation s ⟨hc, hd⟩ p
  rewrite [ParabolicStage.pullFun_nonterminalDensity_eq hI μ φ hφ hb hσ p,
    ParabolicStage.pullFun_nonterminalDensity_eq hI μ φ hφ hb hσ' p]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩

/-- **The density bound in dimension `0`** (Theorem 9.24, TeX l.6242; S-924B's step B1.4 for
`m = 0`): on a window as in `pullFun_nonterminalDensity_eq`, for a chart `φ` of dimension `0` and
an injective local diffeomorphism `ι : N → φ.Carrier` from a `0`-manifold with a metric `h`, the
canonical density at `(t + σ, ι q)` times the `h`-volume of `{q}` is at most `1`: the pull-back of
`μ_{t+σ}` along `φ_{t+σ} ∘ ι` is `v ∘ ι dh` (`RegularChart.comap_slice_comp_eq_withDensity`, the
metrics agreeing in dimension `0`) and has mass at most `1`. -/
theorem ParabolicStage.ofReal_pullFun_mul_volume_le_one (hI : I.OrdConnected)
    (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) (h0 : φ.dim = 0) {t a b : ℝ}
    (hφ : ∀ s ∈ Ioo (t + a) (t + b), s ∈ φ.openTimes) (hb : t + b ∈ I) {σ : ℝ}
    (hσ : σ ∈ Ioo a b) {N : Type w} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (h : SmoothRiemannianMetric (𝓡 0) N) {ι : N → φ.Carrier}
    (hι : IsLocalDiffeomorph (𝓡 0) (𝓡 φ.dim) ∞ ι) (hinj : Function.Injective ι) (q : N) :
    ENNReal.ofReal (pullFun φ id (nonterminalDensity hI μ) (t + σ, ι q)) *
      riemannianVolumeMeasure (𝓡 0) N h {q} ≤ 1 := by
  have : Subsingleton (EuclideanSpace ℝ (Fin φ.dim)) := subsingleton_euclideanSpace_of_eq_zero h0
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
  have := borelSpace_borelOf N
  have := borelSpace_borelOf φ.Carrier
  have hs := hφ (t + σ) ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩
  have hl := hφ ((t + σ + (t + b)) / 2) ⟨by linarith only [hσ.1, hσ.2], by linarith only [hσ.2]⟩
  have hJ : t + σ ∈ nonterminalTimes I := ⟨φ.times_subset hs.1, _, hb, by linarith only [hσ.2]⟩
  have hr : ∃ r, r ∈ nonterminalTimes I ∧ r ∈ φ.times ∧ t + σ < r :=
    ⟨_, ⟨φ.times_subset hl.1, _, hb, by linarith only [hσ.2]⟩, hl.1, by linarith only [hσ.2]⟩
  have hν := φ.comap_eq_withDensity_chartConjugateDensity nonterminalTimes_subset
    (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset) hJ hs.1 hr
  have hc := φ.comap_slice_comp_eq_withDensity h hι hinj hs.1
    (fun _ _ _ => (metric_inner_eq_zero_of_subsingleton _ _ _ _).trans
      (metric_inner_eq_zero_of_subsingleton _ _ _ _).symm) _
    (ENNReal.continuous_ofReal.comp (φ.continuous_chartConjugateDensity nonterminalTimes_subset
      (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset) hJ hs.1
        hr)).measurable hν
  have h1 := congrArg (fun ρ => ρ {q}) hc
  simp only [withDensity_apply _ (measurableSet_singleton q), lintegral_singleton,
    Function.comp_apply] at h1
  rewrite [ParabolicStage.pullFun_nonterminalDensity_eq hI μ φ hφ hb hσ]
  exact h1.symm.trans_le ((Measure.comap_apply_le _ _
    (measurableSet_singleton q).nullMeasurableSet).trans prob_le_one)

end Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **B1.4 for the stages built from a local flow limit** (Theorem 9.24, TeX l.6242; S-924B's
step B1.4, the corrected form of the probe's `ParabolicStage.exists_density_limit`): for the stage
`St = ParabolicStage.ofLocalFlowLimit …` and `a < b`, along a further subsequence the canonical
densities `nonterminalDensity` of `μ^{sub k}`, read through `ψ′_k` with the time offset, converge
in `C^∞_loc` on `(a, b) × domain` to a smooth `v′ ≥ 0` solving the conjugate heat equation of the
limit flow. For `m > 0` this is the density engine on the local flow limit (with
`pullFun_nonterminalDensity_spec`); for `m = 0` the densities are eventually constants bounded by
`vol{q}⁻¹`, and a convergent subsequence of the constants is the limit. -/
theorem ParabolicStage.exists_density_limit_of_eq_ofLocalFlowLimit
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r Tm' Tp' a₂ b₂ R : ℝ} {m : ℕ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hreg : ∀ i, xs (σ i) ∈ (P (some (σ i))).flow.regularPart)
    (hU : ∀ i, (regularSpacetime hI hIn hcompat (some (σ i))).IsOpenUnscathed
      ⟨xs (σ i), hreg i⟩ D Tm' Tp') (hm : 0 < Tm') (hp : 0 < Tp')
    (hwin : ∀ i, Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') ⊆
      (P (some (σ i))).times)
    (hTm : -Tm < a) (hTp : b < Tp) (hTm' : -Tm' < a₂) (hTp' : b₂ < Tp') (hrD : r ≤ D)
    (ha₂ : a₂ < a) (hb₂ : b < b₂) (hab₂ : 2 * a₂ - b₂ < b₂)
    {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 m) (SliceManifold.sliceBallOpens (hI (some (σ i)))
      (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D)}
    (hg : ∀ i s, g i s = SliceManifold.flowBoxMetric (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) _ (((xs (σ i)).time : ℝ) + s))
    {y : ∀ i, SliceManifold.sliceBallOpens (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D}
    (hy : ∀ i, ((y i).1 : (P (some (σ i))).flow.regularPart) = ⟨xs (σ i), hreg i⟩)
    (L : LocalFlowLimit g y hab₂ 0 R)
    (hcap : ∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
      Subtype.val '' (L.chart k '' (L.domain : Set L.Q)))
    (hball : ∀ r' < r,
      IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
        IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r'))
    (hab : a < b) {St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r}
    (hSt : St = ParabolicStage.ofLocalFlowLimit hσ hreg hU hm hp hwin hTm hTp hTm' hTp' hrD ha₂
      hb₂ hab₂ hg hy L hcap hball) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
      (∀ z ∈ Ioo a b ×ˢ (univ : Set St.domain), 0 ≤ v z) ∧
      (∀ σ ∈ Ioo a b, ∀ x : St.domain, HasDerivAt (fun σ' => v (σ', x))
        (-(DifferentialGeometry.Geometry.Operator.laplacian
            (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
            (fun z => v (σ, z)) x -
          DifferentialGeometry.Geometry.Curvature.metricScalarAt (St.limit σ) x * v (σ, x))) σ) ∧
      CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
        (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k))
          (nonterminalDensity (hI (some (St.sub (φ k)))) (P (some (St.sub (φ k)))).conjugate)
          (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) v := by
  subst hSt
  have hwin' : ∀ i, ∀ s ∈ Ioo (((xs (σ i)).time : ℝ) + a) ((xs (σ i)).time + b),
      s ∈ (RegularChart.openFlowBox (hI (some (σ i))) (hIn (some (σ i))) (hcompat (some (σ i)))
        m ⟨xs (σ i), hreg i⟩ (hU i) hm hp).openTimes := fun i s hs => by
    have h1 : s ∈ Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') :=
      ⟨by linarith only [hs.1, hTm', ha₂], by linarith only [hs.2, hTp', hb₂]⟩
    exact RegularChart.mem_openTimes_openFlowBox _ _ _ m _ (hU i) hm hp
      (RegularChart.mem_times_openFlowBox _ _ _ m _ (hU i) hm hp h1 (hwin i h1))
  have hb' : ∀ i, ((xs (σ i)).time : ℝ) + b ∈ (P (some (σ i))).times := fun i =>
    hwin i ⟨by linarith only [hTm', ha₂, hab], by linarith only [hb₂, hTp']⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith only [hab], by linarith only [hab]⟩
  by_cases hm0 : m = 0
  · -- dimension `0`: the domain is a point and the densities are constants
    subst hm0
    have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
    have hsub : Subsingleton L.domain := ⟨fun q q' => L.injective_domainMap 0 (congrArg
      Subtype.val (@Subsingleton.elim _ (subsingleton_connectedComponentOpen_of_subsingleton
        (I := 𝓡 0) (y (L.sub 0))) (L.chart 0 q) (L.chart 0 q')))⟩
    have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 0)
    have := borelSpace_borelOf L.domain
    have q₀ : L.domain := ⟨L.center, L.center_mem⟩
    have hW : ∃ W : ℕ → ℝ, ∀ k, W k = pullFun (RegularChart.openFlowBox
        (hI (some (σ (L.sub k)))) (hIn (some (σ (L.sub k)))) (hcompat (some (σ (L.sub k)))) 0
        ⟨xs (σ (L.sub k)), hreg (L.sub k)⟩ (hU (L.sub k)) hm hp) id
        (nonterminalDensity (hI (some (σ (L.sub k)))) (P (some (σ (L.sub k)))).conjugate)
        (((xs (σ (L.sub k))).time : ℝ) + (a + b) / 2, L.domainMap k q₀) := ⟨_, fun _ => rfl⟩
    obtain ⟨W, hW⟩ := hW
    have hpos : riemannianVolumeMeasure (𝓡 0) L.domain (L.limit 0) {q₀} ≠ 0 := by
      have := riemannianVolumeMeasure_isOpenPosMeasure (L.limit 0)
      exact fun h => isOpen_univ.measure_ne_zero _ ⟨q₀, mem_univ _⟩
        (nonpos_iff_eq_zero.1 ((measure_mono fun q _ => hsub.elim q q₀).trans h.le))
    have hWmem : ∀ k, W k ∈
        Icc 0 (riemannianVolumeMeasure (𝓡 0) L.domain (L.limit 0) {q₀})⁻¹.toReal := fun k =>
      Set.mem_of_eq_of_mem (hW k) ⟨ParabolicStage.pullFun_nonterminalDensity_nonneg _ _ _ _ _,
        (ENNReal.ofReal_le_iff_le_toReal (ENNReal.inv_ne_top.2 hpos)).1
          (ENNReal.le_inv_iff_mul_le.2 (ParabolicStage.ofReal_pullFun_mul_volume_le_one (hI _) _
            _ (by rfl) (hwin' (L.sub k)) (hb' (L.sub k)) hmid (L.limit 0)
            (L.isLocalDiffeomorph_domainMap k) (L.injective_domainMap k) q₀))⟩
    have hlim := isCompact_Icc.tendsto_subseq hWmem
    obtain ⟨v₀, hv₀, φ, hφ, hlim⟩ := hlim
    have hpde : ∀ σ' (x : L.domain), HasDerivAt (fun _ : ℝ => v₀)
        (-(laplacian (LeviCivita (L.limit σ')) (L.limit σ') (fun _ => v₀) x -
          metricScalarAt (L.limit σ') x * v₀)) σ' := fun σ' x => by
      simpa only [laplacian_const, metricScalarAt_eq_zero_of_finrank_eq_zero _
        finrank_euclideanSpace_fin, zero_mul, sub_zero, neg_zero] using hasDerivAt_const σ' v₀
    refine ⟨φ, hφ, fun _ => v₀, contMDiffOn_const, fun _ _ => hv₀.1, fun σ' _ x => hpde σ' x,
      ParabolicStage.cInfLocConvergesOn_of_eqOn_const (isOpen_Ioo.prod isOpen_univ)
        (fun k z hz => ?_) hlim⟩
    obtain ⟨σ', q⟩ := z
    have hq : q = q₀ := hsub.elim q q₀
    subst hq
    exact (ParabolicStage.pullFun_nonterminalDensity_eq_of_dim_eq_zero (hI _) _ _ (by rfl)
      (hwin' (L.sub (φ k))) (hb' (L.sub (φ k))) hz.1 hmid _).trans (hW (φ k)).symm
  · -- dimension `m > 0`: the density engine on the local flow limit
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; exact hm0⟩
    have : ∀ i, SigmaCompactSpace (SliceManifold.sliceBallOpens (hI (some (σ i)))
        (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D) := fun i =>
      SliceManifold.sigmaCompactSpace_opens (hI _) (hIn _) _
    have hsol : ∀ i, IsSolutionOn (toSolutionOn (g i)
        (RealTimeInterval.closed a₂ b₂ (by linarith only [ha₂, hab, hb₂]))) := fun i => by
      have h1 := ((RegularChart.openFlowBox (hI (some (σ i))) (hIn (some (σ i)))
        (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ (hU i) hm hp).isRicciFlowOn.comp_const_add
          ((xs (σ i)).time : ℝ)).isSolutionOn_closed (c := a₂) (d := b₂)
          (by linarith only [ha₂, hab, hb₂]) fun s hs => by
        have h2 : ((xs (σ i)).time : ℝ) + s ∈
            Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') :=
          ⟨by linarith only [hs.1, hTm'], by linarith only [hs.2, hTp']⟩
        exact RegularChart.mem_times_openFlowBox _ _ _ m _ (hU i) hm hp h2 (hwin i h2)
      rewrite [show g i = fun s => _ from funext (hg i)]
      exact h1
    have hspec := fun i => ParabolicStage.pullFun_nonterminalDensity_spec (hI (some (σ i)))
      (P (some (σ i))).conjugate _ (hwin' i) (hb' i) (g i) (hg i)
    have hlim := L.exists_density_smooth_limit_of_subset_of_total_mass (fun k => hsol (L.sub k))
      (fun s hs => show s ∈ Icc a₂ b₂ from ⟨by linarith only [hs.1], hs.2⟩)
      (fun s hs => show s ∈ Ioo a₂ b₂ from ⟨by linarith only [hs.1], hs.2⟩)
      (by linarith only [ha₂]) hab
      hb₂.le (fun i s z => pullFun (RegularChart.openFlowBox (hI (some (σ i)))
        (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ (hU i) hm hp) id
        (nonterminalDensity (hI (some (σ i))) (P (some (σ i))).conjugate)
        (((xs (σ i)).time : ℝ) + s, z)) zero_le_one (fun k => (hspec (L.sub k)).1)
      (fun k => (hspec (L.sub k)).2.1)
      (fun _ _ _ _ => ParabolicStage.pullFun_nonterminalDensity_nonneg _ _ _ _ _)
      (fun k => (hspec (L.sub k)).2.2)
    obtain ⟨φ, v₀, hφ, hvs, hvl, -, hvch, hvpde, hvpos⟩ := hlim
    rewrite [finrank_euclideanSpace_fin] at hvch
    refine ⟨φ, hφ, fun z => v₀ (z.1, z.2.val),
      hvs.comp (contMDiff_id.prodMap contMDiff_subtype_val).contMDiffOn fun z hz =>
        ⟨hz.1, z.2.2⟩, fun z hz => hvpos _ ⟨hz.1, z.2.2⟩, fun σ' hσ' x => hvpde σ' hσ' x, ?_⟩
    exact CInfLocConvergesOn.comp_val (n := m) L.domain ⟨hvl, hvch⟩ (isOpen_Ioo.prod isOpen_univ)
      (fun z hz => ⟨hz.1, z.2.2⟩) (fun _ _ => rfl) fun _ _ => rfl

/-- **B1.4, corrected: a parabolic stage with its density limit exists** (Theorem 9.24,
TeX l.6240–6242; S-924B's step B1.4, the probe's `ParabolicStage.exists_density_limit` folded into
the existence statement, see the module docstring). Under the hypotheses of
`exists_parabolicStage`, there are a stage `St` and a further subsequence `φ` along which the
canonical densities `nonterminalDensity` of `μ^{sub (φ k)}`, read through `ψ′_{φ k}` with the
time offset, converge in `C^∞_loc` on `(a, b) × domain` to a smooth `v′ ≥ 0` solving the
conjugate heat equation of the limit flow. It implies `exists_parabolicStage`. -/
theorem exists_parabolicStage_density_limit {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b) (hTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hr : 0 < r) (hrD : r < D) :
    ∃ St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : ℝ × St.domain → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
      (∀ z ∈ Ioo a b ×ˢ (univ : Set St.domain), 0 ≤ v z) ∧
      (∀ σ ∈ Ioo a b, ∀ x : St.domain, HasDerivAt (fun σ' => v (σ', x))
        (-(DifferentialGeometry.Geometry.Operator.laplacian
            (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
            (fun z => v (σ, z)) x -
          DifferentialGeometry.Geometry.Curvature.metricScalarAt (St.limit σ) x * v (σ, x))) σ) ∧
      CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
        (fun k z => pullFun (St.chart (φ k)) (St.toCarrier (φ k))
          (nonterminalDensity (hI (some (St.sub (φ k)))) (P (some (St.sub (φ k)))).conjugate)
          (((xs (St.sub (φ k))).time : ℝ) + z.1, z.2)) v := by
  refine ParabolicStage.exists_of_forall_ofLocalFlowLimit hS hI hIn hcompat xInf xs hconv hD hc hP
    hTm ha0 hb0 hTp ha hb hr hrD ?_
  intro Tm' Tp' a₂ b₂ R m σ hσ hreg hU hm hp hwin hTm' hTp' ha₂ hb₂ hab₂ g hg y hy L hcap hball
  exact ParabolicStage.exists_density_limit_of_eq_ofLocalFlowLimit hσ hreg hU hm hp hwin hTm hTp
    hTm' hTp' hrD.le ha₂ hb₂ hab₂ hg hy L hcap hball (by linarith only [ha0, hb0]) rfl

end Bamler.MetricFlow.SmoothConvergence
