/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartForward
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBDimFree
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Theorem 9.21(d), chartwise (atlas lane A4)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(d) (`Thm_smooth_convergence_d`, arXiv v2 `synthflow31-arxiv-2.tex` l.5444–5446; its
proof l.6165–6186), in the owner's atlas form: F0's frozen member predicate `TimewiseTendsto`
(`ConvergenceChart`). Atlas lane A4 of scout S-L9's plan, assigned by the lead on the related development
(review notes).

If the convergence is time-wise at `t` along a subsequence `ns` (in the form of
`Realization.timewise`: `ConvergesWithinOnCompacts` along `ns` with time-wise set `J ∪ {t}`) and
`t < sup I^∞`, then for every compact `L` of the limit chart manifold the embedded stage slice
points `φ^{ns k}_t(ψ_{ns k}(x))` converge in `Z_t` to `φ^∞_t(x)`, uniformly for `x ∈ L`.

## Main result

- `ConvergenceChart.timewise_tendsto`: every atlas member satisfies `TimewiseTendsto`, under the
  standing assumptions `Setting` alone (no compatibility of charts, no `MassPos`), in every
  dimension. Only the fields (a) (`metric_tendsto`, `eventually_embedding`) and (c)
  (`converges_iff`, hereditary) of the member are used; (f) is not.

## Proof (the paper's, l.6168–6185)

Fix `x = φ_∞(p, t)` and a later chart time `t₂ > t`. The stage points `x*_n = ψ_n(φ_∞(p, t₂))`
converge to `x* = φ_∞(p, t₂)` within the correspondence by (c), so their conjugate heat kernels at
the time-wise time `t` converge in `W₁` of `Z_t` (Claim 9.23.1, `Cl_CHF_W1_conv` l.5510, in Setting
form `Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`; only the
time-wise `P¹` clause of Theorem 6.15). Proposition 9.16(a) (`Prop_HK_regular` l.5141–5147, chart
form, dimension-free constant) bounds `d_{W₁}(δ_{x(t)}, ν_{x*; t}) ≤ C √(t₂ - t)` at the limit and,
uniformly, at the stages; letting `t₂ ↘ t` gives the claim. Here:

- the `∂_t` line of (a) holds exactly in F0, so the paper's `x'_i := x*_i(t)` is `ψ_i(x)` itself;
- the stage hypotheses of Proposition 9.16(a) (compact chart balls, curvature bounds) come from
  field (a) on a compact ball over the slab `[t, t₂]` (`RegularChart.kernelSpeed_hyps_of_pullback`,
  `RegularChartTimeSlab`); no unscathedness in `R^n` is needed;
- Proposition 9.16(a) at the limit needs `X^∞` almost always intrinsic, which `Setting` states only
  for the stages; the paper derives it from Theorem 8.3 (`Thm_intrinsic_limit` l.4748, used at
  l.5410), here `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`;
- uniformity on the compact `L` does not use Lipschitz bounds of the stage maps (l.6168): the
  pointwise argument is run along converging chart coordinates `q_n → p` (field (c) allows moving
  points), and uniformity follows by contradiction, sequential compactness of `L` (the chart
  manifold is metrizable) and padding of the bad subsequence (`padSubseq`).

## Finding: closed right ends of chart times

`t ∈ K.lim.times` need not be a relatively interior chart time: F0's `RegularChart` allows a
greatest chart time `t < sup I^∞`, where the paper's forward point `x(t*)`, `t* > t`, would not
exist. The new lemma `RegularChart.exists_gt_mem_times_of_isHConcentrated` (`RegularChartForward`)
excludes this for the flows of the setting (`H`-concentration, full support, left-open
intervals), whenever the chart manifold is nonempty; for an empty manifold `L = ∅` and the claim
is vacuous. So `TimewiseTendsto` is true as frozen; no hypothesis is added to F0.

## Labels

`ConvergenceChart.timewise_tendsto` is **C given `Setting`**, on statement-level grounds only:
V-9's corrections (a compact `L` of the chart, `t < sup I^∞`) and the subsequential atlas form; it
rests on no `MassPos`. All other results are **P**. No condition (K) and no named `Prop` packaging
a conclusion is introduced. The small `Setting.*` helpers and `tendsto_padSubseq_const` are generic
and are candidates for relocation to `SmoothConvergence` / `ConvergenceChartSubseq`.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

open MetricFlowPair

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-! ### Small facts on the standing assumptions (relocation candidates) -/

/-- In the setting of Section 9.4, a time of `J ∩ I^∞` is eventually a common time of the
correspondence (label P; generic, a candidate for relocation to `SmoothConvergence`). -/
theorem Setting.eventually_mem_commonTimes {H : ℝ≥0} (hS : Setting P C J H) {t : ℝ}
    (htJ : t ∈ J) (htI : t ∈ I none) : ∀ᶠ n in atTop, t ∈ C.commonTimes (some n) none :=
  (hS.converges t t (by rw [Icc_self]; exact singleton_subset_iff.2 htI)).2.1.mono
    fun _ hn => hn.2 ⟨htJ, le_rfl, le_rfl⟩

/-- The flows of the setting of Section 9.4 have order-connected, left-open time domains: the
time-domain hypotheses of Proposition 9.16 (label P; generic, a candidate for relocation to
`SmoothConvergence`). -/
theorem Setting.ordConnected_leftOpen_times {H : ℝ≥0} (hS : Setting P C J H) (o : Option ℕ) :
    (P o).times.OrdConnected ∧ ∀ t ∈ (P o).times, ∃ s ∈ (P o).times, s < t := by
  have heq : (P o).times = I o := (P o).subset.antisymm (hS.fullyDefined o)
  refine ⟨hS.ordConnected_times o, fun t ht => ?_⟩
  rw [heq] at ht ⊢
  exact hS.leftOpen o t ht

/-- All flows of the setting of Section 9.4, the limit included, are almost always intrinsic: the
stages by assumption, the limit by journal Theorem 8.3 (`Thm_intrinsic_limit`, as the paper notes
at l.5410). Label P; generic, a candidate for relocation to `SmoothConvergence`. -/
theorem Setting.isAlmostAlwaysIntrinsic {H : ℝ≥0} (hS : Setting P C J H) :
    ∀ o, (P o).flow.IsAlmostAlwaysIntrinsic
  | none => hS.converges.isAlmostAlwaysIntrinsic (hS.ordConnected none) hS.hConcentrated
      hS.almostAlwaysIntrinsic
  | some n => hS.almostAlwaysIntrinsic n

/-- **Forward chart times of the limit chart below `sup I^∞`** (label P): a time `t` of the limit
chart of an atlas member with a point, below `sup I^∞`, is followed by a later time of the limit
chart (`RegularChart.exists_gt_mem_times_of_isHConcentrated` for `X^∞`). -/
theorem ConvergenceChart.exists_gt_mem_times {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (p : K.lim.Carrier) {t : ℝ} (ht : t ∈ K.lim.times)
    (htop : ∀ tm, IsGreatest (I none) tm → t < tm) : ∃ s ∈ K.lim.times, t < s := by
  have heq : (P none).times = I none := (P none).subset.antisymm (hS.fullyDefined none)
  obtain ⟨hord, hleft⟩ := hS.ordConnected_leftOpen_times none
  refine K.lim.exists_gt_mem_times_of_isHConcentrated hord hleft (hS.hConcentrated none)
    (P none).conjugate (P none).fullSupport p ht ?_
  by_contra hno
  push Not at hno
  have htI : t ∈ I none := by rw [← heq]; exact K.lim.times_subset ht
  exact lt_irrefl t (htop t ⟨htI, fun s hs => hno s (by rw [heq]; exact hs)⟩)

/-! ### The two kernel estimates

`J'` is the time-wise set of the standing assumptions, `J` the retained set of the member's (c);
they differ in the headline (`J ∪ {t}` against `J`). -/

/-- **Claim 9.23.1 at the forward chart points** (label P): for `t ∈ J'`, a later limit-chart
time `t₂` and chart coordinates `q_n → p`, the conjugate heat kernels at `t` based at the stage
chart points `φ_n(ψ_n(q_n), t₂)` converge in `W₁` of `Z_t` to the kernel based at `φ_∞(p, t₂)`: the
stage points converge within the correspondence by (c) (`convergesIff_self`), and Claim 9.23.1 in
Setting form applies. -/
theorem ConvergenceChart.eventually_wassersteinOnePrimal_kernel_le {H : ℝ≥0} {J' : Set ℝ}
    (hS : Setting P C J' H) (K : ConvergenceChart P C J)
    (hall : ∀ n, K.lim.times ⊆ (K.chart n).times) {t t₂ : ℝ} (ht : t ∈ K.lim.times)
    (ht₂ : t₂ ∈ K.lim.times) (htt₂ : t < t₂) (htJ : t ∈ J') {p : K.lim.Carrier}
    {q : ℕ → K.lim.Carrier} (hq : Tendsto q atTop (𝓝 p)) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ hc : t ∈ C.commonTimes (some n) none,
      wassersteinOnePrimal
        (((P (some n)).flow.kernelProbability ⟨t, (K.chart n).times_subset (hall n ht)⟩
          ⟨t₂, (K.chart n).times_subset (hall n ht₂)⟩ htt₂.le
          ((K.chart n).slice ⟨t₂, hall n ht₂⟩ (K.toCarrier n (q n)))).map
            (C.embedding (some n) ⟨t, hc.1⟩))
        (((P none).flow.kernelProbability ⟨t, K.lim.times_subset ht⟩
          ⟨t₂, K.lim.times_subset ht₂⟩ htt₂.le (K.lim.slice ⟨t₂, ht₂⟩ p)).map
            (C.embedding none ⟨t, hc.2⟩)) ≤ η := by
  let xs : ∀ n, (P (some n)).flow.SpaceTime := fun n =>
    (K.chart n).toSpaceTime (K.toCarrier n (q n), ⟨t₂, hall n ht₂⟩)
  have hpt := (K.convergesIff_self p ⟨t₂, ht₂⟩ xs).mpr
    ⟨fun n => (q n, t₂), Eventually.of_forall fun n => ⟨hall n ht₂, ht₂, rfl⟩,
      hq.prodMk_nhds tendsto_const_nhds⟩
  have heq : (P none).times = I none := (P none).subset.antisymm (hS.fullyDefined none)
  have htI : t ∈ I none := by rw [← heq]; exact K.lim.times_subset ht
  obtain ⟨-, h⟩ := hS.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin hpt htJ
    htI (show t < (extend (K.lim.toSpaceTime (p, ⟨t₂, ht₂⟩)) xs none).time from htt₂)
  filter_upwards [h η hη] with n hn hc
  exact hn hc htt₂

/-- **Proposition 9.16(a) at the limit and stage chart points, with one constant** (label P; the
geometric core). For `t` with a later limit-chart time and `q_n → p` there are `Ca` and a later
time `t₁` such that for every `t₂ ∈ (t, t₁]`:
`d_{W₁}(δ_{φ_∞(p,t)}, ν^∞_{φ_∞(p,t₂); t}) ≤ Ca √(t₂ - t)` and, for large `n`,
`d_{W₁}(δ_{φ_n(ψ_n q_n, t)}, ν^n_{φ_n(ψ_n q_n, t₂); t}) ≤ Ca √(t₂ - t)`. The radius `r` comes
from the curvature bound and the uniform balls of the limit chart over `[t, t₁]`
(`RegularChart.exists_curvDerivNorm_le_of_isCompact`,
`RegularChart.kernelSpeed_hyps_of_curvDerivNorm_le`) and from field (a) at the stages
(`RegularChart.kernelSpeed_hyps_of_pullback`); `A = (t₁ - t)/r²` and `Ca = C(H, A)` is the constant
of the dimension-free Proposition 9.16(a); the limit flow is almost always intrinsic by
Theorem 8.3. -/
theorem ConvergenceChart.exists_kernelSpeed_bound {H : ℝ≥0} {J' : Set ℝ}
    (hS : Setting P C J' H) (K : ConvergenceChart P C J)
    (hall : ∀ n, K.lim.times ⊆ (K.chart n).times) {t : ℝ}
    (ht : t ∈ K.lim.times) (hlater : ∃ s ∈ K.lim.times, t < s) {p : K.lim.Carrier}
    {q : ℕ → K.lim.Carrier} (hq : Tendsto q atTop (𝓝 p)) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∃ t₁ ∈ K.lim.times, t < t₁ ∧ ∀ t₂ (ht₂ : t₂ ∈ K.lim.times)
      (htt₂ : t < t₂), t₂ ≤ t₁ →
      wassersteinOnePrimal (Measure.dirac (K.lim.slice ⟨t, ht⟩ p)).toProbabilityMeasure
          ((P none).flow.kernelProbability ⟨t, K.lim.times_subset ht⟩
            ⟨t₂, K.lim.times_subset ht₂⟩ htt₂.le (K.lim.slice ⟨t₂, ht₂⟩ p)) ≤
        ENNReal.ofReal (Ca * Real.sqrt (t₂ - t)) ∧
      ∀ᶠ n in atTop,
        wassersteinOnePrimal
            (Measure.dirac ((K.chart n).slice ⟨t, hall n ht⟩
              (K.toCarrier n (q n)))).toProbabilityMeasure
            ((P (some n)).flow.kernelProbability ⟨t, (K.chart n).times_subset (hall n ht)⟩
              ⟨t₂, (K.chart n).times_subset (hall n ht₂)⟩ htt₂.le
              ((K.chart n).slice ⟨t₂, hall n ht₂⟩ (K.toCarrier n (q n)))) ≤
          ENNReal.ofReal (Ca * Real.sqrt (t₂ - t)) := by
  obtain ⟨t₁, ht₁, htt₁⟩ := hlater
  have hsub : Icc t t₁ ⊆ K.lim.times := K.lim.ordConnected_times.out ht ht₁
  -- the limit-chart geometry at `p` over `[t, t₁]`
  obtain ⟨R₀, hR₀, hK₀, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (K.lim.metric t₁) p (univ_mem : (univ : Set K.lim.Carrier) ∈ 𝓝 p)
  obtain ⟨C₀, hC₀, hcurv⟩ := K.lim.exists_curvDerivNorm_le_of_isCompact ht ht₁ htt₁ hK₀
  set Λ := slabDistortion K.lim.dim C₀ t t₁ with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_slabDistortion hC₀ htt₁.le
  -- the closeness scale of (a)
  set δ : ℝ := min (1 / 2) (1 / (2 * ((K.lim.dim : ℝ) + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδn : (K.lim.dim : ℝ) * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * ((K.lim.dim : ℝ) + 1)) := min_le_right _ _
    have h2 : (K.lim.dim : ℝ) * (1 / (2 * ((K.lim.dim : ℝ) + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
  -- the radius
  set C₁ := stageCurvConst K.lim.dim C₀ δ with hC₁
  have hC₁0 : 0 ≤ C₁ := by simp only [hC₁, stageCurvConst]; positivity
  have hC₀C₁ : C₀ ≤ C₁ := by
    simp only [hC₁, stageCurvConst]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (K.lim.dim : ℝ)) hδ.le)
      (by linarith : (0 : ℝ) ≤ C₀ + 360)]
  set r : ℝ := min (R₀ / (4 * Real.sqrt (2 * Λ))) (1 / Real.sqrt (C₁ + 1)) with hrdef
  have hsqΛ : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrC : C₁ ≤ (r ^ 2)⁻¹ := by
    have hr2 : r ^ 2 ≤ 1 / (C₁ + 1) := by
      have h := pow_le_pow_left₀ hr.le (min_le_right _ _ : r ≤ 1 / Real.sqrt (C₁ + 1)) 2
      rwa [div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ C₁ + 1 by linarith)] at h
    have h := (le_one_div (pow_pos hr 2) (show (0 : ℝ) < C₁ + 1 by linarith)).1 hr2
    rw [one_div] at h
    linarith
  have hrR : 4 * r * Real.sqrt (2 * Λ) ≤ R₀ := by
    have h := mul_le_mul_of_nonneg_right (min_le_left _ _ : r ≤ R₀ / (4 * Real.sqrt (2 * Λ)))
      (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt (2 * Λ))
    rw [div_mul_cancel₀ _ (by positivity)] at h
    linarith
  have hrRlim : r * Real.sqrt Λ ≤ R₀ := by
    have h1 : Real.sqrt Λ ≤ Real.sqrt (2 * Λ) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le, Real.sqrt_nonneg Λ]
  -- Proposition 9.16(a), dimension-free
  set Aconst : ℝ := (t₁ - t) / r ^ 2 with hA
  obtain ⟨Ca, hCa, hW⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u}
      H Aconst
  refine ⟨Ca, hCa.le, t₁, ht₁, htt₁, fun t₂ ht₂ htt₂ ht₂₁ => ⟨?_, ?_⟩⟩
  · -- the limit chart
    obtain ⟨hord, hleft⟩ := hS.ordConnected_leftOpen_times none
    have hTA : t₂ - t ≤ Aconst * r ^ 2 := by
      rw [hA, div_mul_cancel₀ _ (by positivity)]; linarith
    obtain ⟨hc, hk⟩ := K.lim.kernelSpeed_hyps_of_curvDerivNorm_le ht ht₁ htt₁ hK₀ hcurv
      hrRlim (hC₀C₁.trans hrC) ⟨htt₂.le, ht₂₁⟩
    exact hW (P none).flow hord hleft (hS.hConcentrated none) (hS.isAlmostAlwaysIntrinsic none)
      K.lim p ⟨t, K.lim.times_subset ht⟩ ⟨t₂, K.lim.times_subset ht₂⟩ ht ht₂ htt₂.le hr hTA hc hk
  · -- the stage charts, from (a) on `B̄_{g_{t₁}}(p, R₀)` over `[t, t₁]`
    have hc0 : Tendsto (fun y => riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t₁) p y)
        (𝓝 p) (𝓝 (riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t₁) p p)) :=
      (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
        (K.lim.metric t₁) p).tendsto p
    rw [riemannianEDistOf_self] at hc0
    have hqball : ∀ᶠ n in atTop, riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t₁) p (q n) <
        ENNReal.ofReal (R₀ / 2) :=
      (hc0.comp hq).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
    filter_upwards [K.metric_tendsto _ hK₀ t t₁ hsub 2 δ hδ, K.eventually_embedding, hqball]
      with n hclose hemb hqn
    obtain ⟨hn, hclose⟩ := hclose
    obtain ⟨hord, hleft⟩ := hS.ordConnected_leftOpen_times (some n)
    have hTA : t₂ - t ≤ Aconst * r ^ 2 := by
      rw [hA, div_mul_cancel₀ _ (by positivity)]; linarith
    obtain ⟨hc, hk⟩ := K.lim.kernelSpeed_hyps_of_pullback (K.chart n) (K.toCarrier n) hn
      hemb.2.1 ht ht₁ htt₁ hR₀ hK₀ hcurv hδ.le hδn (min_le_left _ _) hclose hqn hrR hrC
      ⟨htt₂.le, ht₂₁⟩
    exact hW (P (some n)).flow hord hleft (hS.hConcentrated (some n))
      (hS.isAlmostAlwaysIntrinsic (some n)) (K.chart n) (K.toCarrier n (q n))
      ⟨t, (K.chart n).times_subset (hall n ht)⟩ ⟨t₂, (K.chart n).times_subset (hall n ht₂)⟩
      (hall n ht) (hall n ht₂) htt₂.le hr hTA hc hk

/-- The push-forward of a Dirac probability is the Dirac probability of the image. -/
private theorem map_dirac_toProbabilityMeasure' {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) (a : X) :
    (Measure.dirac a).toProbabilityMeasure.map f = (Measure.dirac (f a)).toProbabilityMeasure := by
  apply Subtype.ext
  exact Measure.map_dirac' hf a

/-! ### Pointwise, along converging coordinates; uniformly on compacts; the headline -/

/-- **Theorem 9.21(d) along converging chart coordinates** (label P): if all stage charts contain
the limit-chart times, `t ∈ J'` has a later limit-chart time and `q_n → p`, then the embedded stage
points `φ_n(ψ_n q_n, t)` converge in `Z_t` to `φ_∞(p, t)`. The paper's proof of (d), l.6168–6185,
with the `∂_t` line of (a) exact (`x'_i = ψ_i(x)`): Proposition 9.16(a) at both ends and Claim
9.23.1 at the forward points, then `t₂ ↘ t`. -/
theorem ConvergenceChart.eventually_edist_lt_of_tendsto {H : ℝ≥0} {J' : Set ℝ}
    (hS : Setting P C J' H) (K : ConvergenceChart P C J)
    (hall : ∀ n, K.lim.times ⊆ (K.chart n).times) {t : ℝ}
    (ht : t ∈ K.lim.times) (htJ : t ∈ J') (hlater : ∃ s ∈ K.lim.times, t < s)
    {p : K.lim.Carrier} {q : ℕ → K.lim.Carrier} (hq : Tendsto q atTop (𝓝 p)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ hc : t ∈ C.commonTimes (some n) none,
      edist (C.embedding (some n) ⟨t, hc.1⟩
          ((K.chart n).slice ⟨t, hall n ht⟩ (K.toCarrier n (q n))))
        (C.embedding none ⟨t, hc.2⟩ (K.lim.slice ⟨t, ht⟩ p)) < ENNReal.ofReal ε := by
  obtain ⟨Ca, hCa, t₁, ht₁, htt₁, hbound⟩ := K.exists_kernelSpeed_bound hS hall ht hlater hq
  -- choose `t₂ ∈ (t, t₁]` with `Ca √(t₂ - t) ≤ ε / 4`
  set d : ℝ := min (t₁ - t) ((ε / (4 * (Ca + 1))) ^ 2) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by positivity)
  set t₂ := t + d with ht₂def
  have htt₂ : t < t₂ := by linarith
  have ht₂₁ : t₂ ≤ t₁ := by linarith [min_le_left (t₁ - t) ((ε / (4 * (Ca + 1))) ^ 2)]
  have ht₂ : t₂ ∈ K.lim.times := K.lim.ordConnected_times.out ht ht₁ ⟨htt₂.le, ht₂₁⟩
  have hsmall : Ca * Real.sqrt (t₂ - t) ≤ ε / 4 := by
    have h1 : Real.sqrt (t₂ - t) ≤ ε / (4 * (Ca + 1)) := by
      rw [show t₂ - t = d by ring]
      calc Real.sqrt d ≤ Real.sqrt ((ε / (4 * (Ca + 1))) ^ 2) :=
            Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε / (4 * (Ca + 1)) := Real.sqrt_sq (by positivity)
    calc Ca * Real.sqrt (t₂ - t) ≤ Ca * (ε / (4 * (Ca + 1))) :=
          mul_le_mul_of_nonneg_left h1 hCa
      _ ≤ (Ca + 1) * (ε / (4 * (Ca + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  have hsm : ENNReal.ofReal (Ca * Real.sqrt (t₂ - t)) ≤ ENNReal.ofReal (ε / 4) :=
    ENNReal.ofReal_le_ofReal hsmall
  obtain ⟨hlim, hstage⟩ := hbound t₂ ht₂ htt₂ ht₂₁
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [hstage, K.eventually_wassersteinOnePrimal_kernel_le hS hall ht ht₂ htt₂ htJ hq hη]
    with n hn hkern hc
  have hi := C.isometry_embedding none ⟨t, hc.2⟩
  have hj := C.isometry_embedding (some n) ⟨t, hc.1⟩
  -- the triangle inequality in `Z_t` through the two kernels
  calc edist (C.embedding (some n) ⟨t, hc.1⟩
          ((K.chart n).slice ⟨t, hall n ht⟩ (K.toCarrier n (q n))))
        (C.embedding none ⟨t, hc.2⟩ (K.lim.slice ⟨t, ht⟩ p))
      = wassersteinOnePrimal
          ((Measure.dirac ((K.chart n).slice ⟨t, hall n ht⟩
            (K.toCarrier n (q n)))).toProbabilityMeasure.map (C.embedding (some n) ⟨t, hc.1⟩))
          ((Measure.dirac (K.lim.slice ⟨t, ht⟩ p)).toProbabilityMeasure.map
            (C.embedding none ⟨t, hc.2⟩)) := by
        rw [map_dirac_toProbabilityMeasure' hj.continuous.measurable,
          map_dirac_toProbabilityMeasure' hi.continuous.measurable,
          wassersteinOnePrimal_dirac_dirac_of_borel]
    _ ≤ _ := (wassersteinOnePrimal_map_triangle _
          (((P (some n)).flow.kernelProbability ⟨t, (K.chart n).times_subset (hall n ht)⟩
            ⟨t₂, (K.chart n).times_subset (hall n ht₂)⟩ htt₂.le
            ((K.chart n).slice ⟨t₂, hall n ht₂⟩ (K.toCarrier n (q n))))) _ hj hj hi).trans
          (add_le_add le_rfl (wassersteinOnePrimal_map_triangle _
            ((P none).flow.kernelProbability ⟨t, K.lim.times_subset ht⟩
              ⟨t₂, K.lim.times_subset ht₂⟩ htt₂.le (K.lim.slice ⟨t₂, ht₂⟩ p)) _ hj hi hi))
    _ ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
        gcongr
        · rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hj]
          exact hn.trans hsm
        · exact hkern hc
        · rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hi, wassersteinOnePrimal_comm]
          exact hlim.trans hsm
    _ < ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

/-- A padded subsequence converges to the padding value if the subsequence does (label P;
generic, a candidate for relocation to `ConvergenceChartSubseq`). -/
theorem tendsto_padSubseq_const {X : Type*} [TopologicalSpace X] {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {y : ℕ → X} {a : X} (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto (padSubseq (X := fun _ => X) (κ := κ) y (fun _ => a)) atTop (𝓝 a) := by
  rw [tendsto_nhds]
  intro U hU haU
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hy (hU.mem_nhds haU))
  refine eventually_atTop.2 ⟨κ j₀, fun n hn => ?_⟩
  by_cases h : ∃ j, κ j = n
  · obtain ⟨j, rfl⟩ := h
    rw [padSubseq_apply hκ]
    exact hj₀ j (hκ.le_iff_le.1 hn)
  · rw [padSubseq_of_forall_ne _ _ (not_exists.1 h)]
    exact haU

/-- **Theorem 9.21(d) uniformly on a compact set of the limit chart** (label P): by contradiction,
a compact `L` (sequentially compact, the chart manifold being metrizable), padding of the bad
subsequence (`padSubseq`) and (M); the limit slice map is continuous (`localIsometry`). -/
theorem ConvergenceChart.eventually_forall_edist_lt {H : ℝ≥0} {J' : Set ℝ}
    (hS : Setting P C J' H) (K : ConvergenceChart P C J)
    (hall : ∀ n, K.lim.times ⊆ (K.chart n).times) {t : ℝ}
    (ht : t ∈ K.lim.times) (htJ : t ∈ J') (hlater : ∃ s ∈ K.lim.times, t < s)
    {L : Set K.lim.Carrier} (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ L, ∀ hc : t ∈ C.commonTimes (some n) none,
      edist (C.embedding (some n) ⟨t, hc.1⟩
          ((K.chart n).slice ⟨t, hall n ht⟩ (K.toCarrier n p)))
        (C.embedding none ⟨t, hc.2⟩ (K.lim.slice ⟨t, ht⟩ p)) < ENNReal.ofReal ε := by
  classical
  have := Manifold.metrizableSpace (𝓡 K.lim.dim) K.lim.Carrier
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨σ, hσ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
  simp only [not_forall, not_lt] at hbad
  choose x hxL hc hge using hbad
  obtain ⟨p, -, τ, hτ, hxτ⟩ := hL.tendsto_subseq hxL
  have hκ : StrictMono (σ ∘ τ) := hσ.comp hτ
  set Q : ℕ → K.lim.Carrier :=
    padSubseq (X := fun _ => K.lim.Carrier) (κ := σ ∘ τ) (fun j => x (τ j)) (fun _ => p) with hQ
  have hQκ : ∀ j, Q ((σ ∘ τ) j) = x (τ j) := fun j => padSubseq_apply hκ _ _ j
  have hQt : Tendsto Q atTop (𝓝 p) := tendsto_padSubseq_const hκ hxτ
  have hM := K.eventually_edist_lt_of_tendsto hS hall ht htJ hlater hQt (half_pos hε)
  -- continuity of the limit slice at `p`
  have hcont : Tendsto (fun j => edist (K.lim.slice ⟨t, ht⟩ (x (τ j))) (K.lim.slice ⟨t, ht⟩ p))
      atTop (𝓝 0) := by
    obtain ⟨U, hU, hiso⟩ := K.lim.localIsometry ⟨t, ht⟩ p
    have hc0 : Tendsto (fun y => riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t) p y)
        (𝓝 p) (𝓝 (riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t) p p)) :=
      (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
        (K.lim.metric t) p).tendsto p
    rw [riemannianEDistOf_self] at hc0
    refine (hc0.comp hxτ).congr' ?_
    filter_upwards [hxτ hU] with j hj
    change riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t) p (x (τ j)) = _
    rw [hiso (x (τ j)) hj p (mem_of_mem_nhds hU), riemannianEDistOf_comm]
  obtain ⟨j, hj1, hj2⟩ := ((hκ.tendsto_atTop.eventually hM).and
    (hcont.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε))))).exists
  have h1 := hj1 (hc (τ j))
  rw [hQκ] at h1
  have h2 := hge (τ j)
  have hi := C.isometry_embedding none ⟨t, (hc (τ j)).2⟩
  have h3 : edist (C.embedding none ⟨t, (hc (τ j)).2⟩ (K.lim.slice ⟨t, ht⟩ p))
      (C.embedding none ⟨t, (hc (τ j)).2⟩ (K.lim.slice ⟨t, ht⟩ (x (τ j)))) <
      ENNReal.ofReal (ε / 2) := by
    rw [hi.edist_eq, edist_comm]; exact hj2
  have := (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_add h1 h3)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
  exact absurd h2 (not_le.2 this)

/-- **Theorem 9.21(d), chartwise** (Bamler 2023, `Thm_smooth_convergence_d`; atlas lane A4).
Under the standing assumptions of Section 9.4, every atlas member `K` satisfies F0's
`TimewiseTendsto`: along a subsequence `ns` time-wise at a limit-chart time `t < sup I^∞`, the
embedded stage slice points converge in `Z_t` to the limit slice points, uniformly on every
compact set of the limit chart manifold. No compatibility of charts is assumed; only the fields
(a) and (c) of `K` are used.

Label **C given `Setting`**, on statement-level grounds only (V-9: a compact `L` of the chart
and `t < sup I^∞`; the subsequential atlas form); no `MassPos`. Proof: the standing assumptions
pass to `ns` (`Setting.subsequence`) and to a tail on which every stage chart contains the limit
chart times; a later limit-chart time exists (`ConvergenceChart.exists_gt_mem_times`); then
`ConvergenceChart.eventually_forall_edist_lt`. -/
theorem ConvergenceChart.timewise_tendsto {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) : TimewiseTendsto K := by
  intro ns hns t ht hconv htop L hL ε hε
  have hS₁ := hS.subsequence hconv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (K.comp hns).eventually_embedding
  have hN' : StrictMono (· + N : ℕ → ℕ) := fun _ _ h => Nat.add_lt_add_right h N
  have hS₂ := hS₁.comp_strictMono hN'
  have hall : ∀ k, ((K.comp hns).comp hN').lim.times ⊆
      (((K.comp hns).comp hN').chart k).times := fun k => (hN (k + N) le_add_self).1
  rcases L.eq_empty_or_nonempty with rfl | ⟨p₀, -⟩
  · exact Eventually.of_forall fun _ p hp => absurd hp (notMem_empty p)
  have hlater := K.exists_gt_mem_times hS p₀ ht htop
  have htI : t ∈ I none := by
    rw [← (P none).subset.antisymm (hS.fullyDefined none)]; exact K.lim.times_subset ht
  have hU := ((K.comp hns).comp hN').eventually_forall_edist_lt hS₂ hall ht
    (Or.inr rfl) hlater hL hε
  have hcT := hS₂.eventually_mem_commonTimes (t := t) (Or.inr rfl) htI
  refine Filter.eventually_of_eventually_add N ?_
  filter_upwards [hU, hcT] with k hk hck p hp
  exact ⟨hall k ht, hck, hk p hp hck⟩

end Bamler.MetricFlow.SmoothConvergence
