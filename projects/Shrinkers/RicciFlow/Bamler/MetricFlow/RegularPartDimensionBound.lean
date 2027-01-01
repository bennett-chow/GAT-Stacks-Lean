/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.BlowUpChartVariance
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic

/-!
# Journal Proposition 9.18: `dim x ≤ H/4` on the regular part

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.18 (`Prop_H_dim_bound`, arXiv 2008.09298v2, statement l.5172, proof l.5372-5386):
if `X` is an `H`-concentrated metric flow with regular part `R`, then `dim x ≤ H/4` for all
`x ∈ R`. Following V-9 (Claim 3), the flow is also assumed almost always intrinsic and the time
interval `I` left-open (order-connected, without least element); the paper's proof uses both
(through Lemma 9.19).

## The mass input K

`RegularChart.WorldlineKernelConcentration φ p t ht` (**label K, not proved here**): for every
`ε > 0` there are `D > 0` and `τ₀ > 0` such that for every time `s ∈ I ∩ I'` with
`t - τ₀ < s < t`, `ν_{x;s}(φ_s(B_{g'_s}(p, D √(t - s)))) ≥ 1 - ε`, `x = φ_t(p)`. It follows from
Lemma 9.19(a) (`W₁(δ_{x(s)}, ν_{x;s}) ≤ C √(t - s)`, Air CP3) by Markov's inequality with
`D = C / ε`, given the chart form of Proposition 9.17(c); this is the Air corollary in
`RegularPartKernelSpeed.lean`, with the same quantifier order and the same ball. The proof below
uses only the consequence that `ν_{x;s}` eventually gives mass at least `1 - ε` to `φ_s(V)` for
every fixed neighbourhood `V` of `p` (`WorldlineKernelConcentration.eventually_le_comap`); no rate
is used.

## Route

The direct second-moment argument of `RicciFlow.Analysis.Heat.BlowUp`
(`four_mul_finrank_le_of_chart_variance`), applied in a regular chart at an interior time `t` of
its interval, to the kernel density `v` of `ν_{x;s}` (IC-30, `kernelDensity`), with
`δ_s(a, b) = d_s(φ_s a, φ_s b)`:
- the variance hypothesis is `H`-concentration, `Var(ν_{x;s}) ≤ H (t - s)`, read through the
  measurable embedding `φ_s` (`lintegral_lintegral_edist_comap_le`);
- chart-ball agreement holds at intrinsic times (Air S6, `chartBallsAgreeAt_of_isIntrinsicAt`),
  which are dense since `X` is almost always intrinsic
  (`IsAlmostAlwaysIntrinsic.exists_isIntrinsicAt_mem_Ioo`).

No blow-up limit, compactness theorem or Lemma 9.19 beyond K is used.

## Main results

- `RegularChart.four_mul_dim_le`: `4 dim φ ≤ H` for a regular chart with K at one interior time.
- `HasLocalDimension.four_mul_le`: **Proposition 9.18**, `F.HasLocalDimension x n → 4 n ≤ H`,
  under K at the interior chart points.
- `four_mul_localDimension_le`, `RegularChart.dim_le_floor`, `RegularChart.dim_le_floor_of_family`:
  the corollaries for `dim x` and the uniform bound `dim ≤ ⌊H/4⌋` for charts of a family of flows.
-/

open Set Filter MeasureTheory Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.BlowUp
open RicciFlow.Analysis.Heat.Evolving (MetricFamilyLocallySmoothOn.metricFamilySmoothOn)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

section Variance

/-- **Variance through a measurable embedding.** For a measurable embedding `f` into a
pseudo-extended-metric space, the double integral of `d(f a, f b)²` against `f^* ν` is at most
the metric variance `∫∫ d(x, y)² dν dν`. -/
theorem lintegral_lintegral_edist_comap_le {X Y : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {f : X → Y} (hf : MeasurableEmbedding f)
    (ν : Measure Y) :
    ∫⁻ a, ∫⁻ b, edist (f a) (f b) ^ 2 ∂Measure.comap f ν ∂Measure.comap f ν ≤
      ∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂ν ∂ν := by
  have hmap : Measure.map f (Measure.comap f ν) ≤ ν := by
    rw [hf.map_comap]
    exact Measure.restrict_le_self
  have hle : ∀ G : Y → ℝ≥0∞, ∫⁻ a, G (f a) ∂Measure.comap f ν ≤ ∫⁻ y, G y ∂ν := fun G => by
    rw [← hf.lintegral_map]
    exact lintegral_mono' hmap le_rfl
  calc ∫⁻ a, ∫⁻ b, edist (f a) (f b) ^ 2 ∂Measure.comap f ν ∂Measure.comap f ν
      ≤ ∫⁻ a, ∫⁻ y, edist (f a) y ^ 2 ∂ν ∂Measure.comap f ν :=
        lintegral_mono fun a => hle fun y => edist (f a) y ^ 2
    _ ≤ ∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂ν ∂ν := hle fun x => ∫⁻ y, edist x y ^ 2 ∂ν

end Variance


namespace RegularChart

variable (φ : F.RegularChart)

/-- **The mass input K** (label K; the Air corollary of Lemma 9.19(a), CP3): for every `ε > 0`
there are `D > 0` and `τ₀ > 0` such that for every time `s ∈ I ∩ I'` with `t - τ₀ < s < t`, the
conjugate heat kernel `ν_{x;s}` of `x = φ_t(p)` gives mass at least `1 - ε` to the slice image of
the chart ball `B_{g'_s}(p, D √(t - s))`. -/
def WorldlineKernelConcentration (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ (s : I) (hs : (s : ℝ) ∈ φ.times) (hst : s < t), (t : ℝ) - τ₀ < s →
      1 - ε ≤ ((F.kernelProbability s t hst.le (φ.slice ⟨t, ht⟩ p))
        (φ.slice ⟨s, hs⟩ '' riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s))) : ℝ)

end RegularChart

section Chart

variable {φ : F.RegularChart}

/-- The chart metric of a regular chart is smooth on every closed slab of its interval. -/
theorem RegularChart.metricFamilySmoothOn_of_mem (φ : F.RegularChart) {c d : ℝ}
    (hc : c ∈ φ.times) (hd : d ∈ φ.times) :
    ∀ a b (hab : a ≤ b), c ≤ a → b ≤ d →
      MetricFamilySmoothOn (RealTimeInterval.closed a b hab) φ.metric := fun a b hab ha hb =>
  (φ.isRicciFlowOn.locallySmooth a (φ.ordConnected_times.out hc hd ⟨ha, hab.trans hb⟩) b
    (φ.ordConnected_times.out hc hd ⟨ha.trans hab, hb⟩) hab).metricFamilySmoothOn hab

/-- Times strictly between two chart times `c < t` with `t` a chart time are kernel times of
`φ` at `t`. -/
theorem RegularChart.mem_kernelTimes_of_mem_Ioo (φ : F.RegularChart) {c t s : ℝ}
    (hc : c ∈ φ.times) (ht : t ∈ φ.times) (hs : s ∈ Ioo c t) : s ∈ φ.kernelTimes t := by
  have hm : (s + t) / 2 ∈ Icc c t := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
  exact ⟨φ.ordConnected_times.out hc ht ⟨hs.1.le, hs.2.le⟩, hs.2, (s + t) / 2,
    φ.ordConnected_times.out hc ht hm, by linarith [hs.2], by linarith [hs.2]⟩

/-- **K implies concentration near the worldline in the chart.** Under K at an interior time `t`
of the chart interval, for every neighbourhood `V` of `p` and `ε > 0`, eventually as `s ↗ t` the
pulled-back kernel `v_s dg'_s = φ_s^* ν_{x;s}` gives mass at least `1 - ε` to `V`. -/
theorem RegularChart.WorldlineKernelConcentration.eventually_le_densityMeasure (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {p : φ.Carrier} {t : I} {ht : (t : ℝ) ∈ φ.times}
    (hK : φ.WorldlineKernelConcentration p t ht) {c d : ℝ} (hc : c ∈ φ.times)
    (hd : d ∈ φ.times) (hct : c < t) (htd : (t : ℝ) < d) {V : Set φ.Carrier} (hV : V ∈ 𝓝 p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[<] (t : ℝ), ENNReal.ofReal (1 - ε) ≤
      densityMeasure φ.metric (φ.kernelDensity (φ.toSpaceTime (p, ⟨t, ht⟩))) s V := by
  set x := φ.toSpaceTime (p, ⟨t, ht⟩) with hx
  have hcd : c ≤ d := (hct.trans htd).le
  obtain ⟨W, hWo, hWV, ρ, hρ, τ, hτ, hball⟩ := exists_riemannianBallOf_subset hcd
    (φ.metricFamilySmoothOn_of_mem hc hd c d hcd le_rfl le_rfl) hct htd p hV
  obtain ⟨D, hD, τ₀, hτ₀, hKs⟩ := hK ε hε
  set τ' := min (min τ τ₀) ((ρ / D) ^ 2) with hτ'def
  have hτ' : 0 < τ' := lt_min (lt_min hτ hτ₀) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show max c ((t : ℝ) - τ') < t from
    max_lt hct (by linarith))] with s hs
  have hsc : s ∈ Ioo c t := ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
  have hsτ : (t : ℝ) - τ' < s := lt_of_le_of_lt (le_max_right _ _) hs.1
  have hkt : s ∈ φ.kernelTimes x.time := φ.mem_kernelTimes_of_mem_Ioo hc ht hsc
  have hsφ : s ∈ φ.times := hkt.1
  have hsI : s ∈ I := φ.times_subset hsφ
  have hacc : IsLeftAccumulationTime I s := isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have hemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsφ⟩ hacc
  -- the ball of radius `D √(t - s)` lies in `W`
  have hsqrt : D * Real.sqrt ((t : ℝ) - s) ≤ ρ := by
    have h1 : (t : ℝ) - s < (ρ / D) ^ 2 := by
      have := min_le_right (min τ τ₀) ((ρ / D) ^ 2); linarith
    have h2 : Real.sqrt ((t : ℝ) - s) ≤ ρ / D := by
      rw [Real.sqrt_le_left (by positivity)]
      exact h1.le
    calc D * Real.sqrt ((t : ℝ) - s) ≤ D * (ρ / D) := mul_le_mul_of_nonneg_left h2 hD.le
      _ = ρ := by field_simp
  have hsub : riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s)) ⊆ W :=
    (riemannianBallOf_mono _ _ hsqrt).trans (hball s ⟨by
      have := min_le_left (min τ τ₀) ((ρ / D) ^ 2)
      have := min_le_left τ τ₀; linarith, by linarith [hs.2]⟩)
  -- K at `s`
  have hτ₀s : (t : ℝ) - τ₀ < s := by
    have := min_le_left (min τ τ₀) ((ρ / D) ^ 2)
    have := min_le_right τ τ₀; linarith
  have hKss := hKs ⟨s, hsI⟩ hsφ hs.2 hτ₀s
  -- conversion to measures
  have hdens := φ.comap_kernel_eq_withDensity_kernelDensity x hkt
  have hμ : densityMeasure φ.metric (φ.kernelDensity x) s = Measure.comap (φ.slice ⟨s, hsφ⟩)
      (F.kernel ⟨s, hsI⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p)) := hdens.symm
  rw [hμ]
  calc ENNReal.ofReal (1 - ε)
      ≤ ENNReal.ofReal ((F.kernelProbability ⟨s, hsI⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p))
          (φ.slice ⟨s, hsφ⟩ '' riemannianBallOf (φ.metric s) p
            (D * Real.sqrt ((t : ℝ) - s))) : ℝ) := ENNReal.ofReal_le_ofReal hKss
    _ = F.kernel ⟨s, hsI⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p) (φ.slice ⟨s, hsφ⟩ ''
          riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s))) := by
        rw [ENNReal.ofReal_coe_nnreal, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        rfl
    _ ≤ F.kernel ⟨s, hsI⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p) (φ.slice ⟨s, hsφ⟩ '' W) :=
        measure_mono (image_mono hsub)
    _ = Measure.comap (φ.slice ⟨s, hsφ⟩) (F.kernel ⟨s, hsI⟩ t hs.2.le
          (φ.slice ⟨t, ht⟩ p)) W := (hemb.comap_apply _ W).symm
    _ ≤ Measure.comap (φ.slice ⟨s, hsφ⟩) (F.kernel ⟨s, hsI⟩ t hs.2.le
          (φ.slice ⟨t, ht⟩ p)) V := measure_mono hWV

/-- An interior time of the chart interval lies strictly between two chart times. -/
theorem RegularChart.exists_mem_times_lt_lt (φ : F.RegularChart) {t : ℝ}
    (htn : φ.times ∈ 𝓝 t) : ∃ c d, c ∈ φ.times ∧ d ∈ φ.times ∧ c < t ∧ t < d := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 htn
  refine ⟨t - ε₀ / 2, t + ε₀ / 2, hball ?_, hball ?_, by linarith, by linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **`4 dim φ ≤ H` from concentration in the chart** (journal Proposition 9.18, chart form, with
the mass input in its weakest form). Let `X` be an `H`-concentrated, almost always intrinsic metric
flow over a left-open interval, `φ` a regular chart, `p` a point of its manifold and `t ∈ I` a time
in the interior of the chart interval such that, for every neighbourhood `V` of `p` and `ε > 0`,
eventually as `s ↗ t` the pulled-back kernel `φ_s^* ν_{x;s}` (`x = φ_t(p)`) gives mass at least
`1 - ε` to `V`. Then `4 dim φ ≤ H`. -/
theorem RegularChart.four_mul_dim_le_of_eventually_le (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart) (p : φ.Carrier) (t : I)
    (ht : (t : ℝ) ∈ φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ))
    (hconc : ∀ V ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] (t : ℝ), ENNReal.ofReal (1 - ε) ≤
      densityMeasure φ.metric (φ.kernelDensity (φ.toSpaceTime (p, ⟨t, ht⟩))) s V) :
    (4 * φ.dim : ℝ) ≤ H := by
  classical
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 htn
  set c := (t : ℝ) - ε₀ / 2 with hcdef
  set d := (t : ℝ) + ε₀ / 2 with hddef
  have hc : c ∈ φ.times := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, hcdef, abs_lt]
    constructor <;> linarith
  have hd : d ∈ φ.times := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, hddef, abs_lt]
    constructor <;> linarith
  have hct : c < t := by linarith
  have htd : (t : ℝ) < d := by linarith
  set x := φ.toSpaceTime (p, ⟨t, ht⟩) with hx
  set v := φ.kernelDensity x with hvdef
  have hkt : ∀ s ∈ Ioo c (t : ℝ), s ∈ φ.kernelTimes x.time := fun s hs =>
    φ.mem_kernelTimes_of_mem_Ioo hc ht hs
  have hv : ∀ a b, c < a → a ≤ b → b < t → IsConjugateHeatOn φ.metric a b v :=
    fun a b ha hab hb => φ.isConjugateHeatOn_kernelDensity x (hkt a ⟨ha, hab.trans_lt hb⟩)
      (hkt b ⟨ha.trans_le hab, hb⟩) hab
  have hv0 : ∀ s ∈ Ioo c (t : ℝ), ∀ y, 0 ≤ v s y := fun s hs y =>
    φ.kernelDensity_nonneg x (hkt s hs) y
  have hsI : ∀ s ∈ Ioo c (t : ℝ), s ∈ I := fun s hs => φ.times_subset (hkt s hs).1
  have hμ : ∀ s (hs : s ∈ Ioo c (t : ℝ)), densityMeasure φ.metric v s =
      Measure.comap (φ.slice ⟨s, (hkt s hs).1⟩)
        (F.kernel ⟨s, hsI s hs⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p)) := fun s hs =>
    (φ.comap_kernel_eq_withDensity_kernelDensity x (hkt s hs)).symm
  have hemb : ∀ s (hs : s ∈ Ioo c (t : ℝ)), MeasurableEmbedding (φ.slice ⟨s, (hkt s hs).1⟩) :=
    fun s hs => φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, (hkt s hs).1⟩
      (isLeftAccumulationTime_of_leftOpen hI hIl (hsI s hs))
  have hmass : ∀ s ∈ Ioo c (t : ℝ), densityMeasure φ.metric v s univ ≤ 1 := by
    intro s hs
    rw [hμ s hs, (hemb s hs).comap_apply]
    exact prob_le_one
  -- intrinsic times
  set S : Set ℝ := {s | s ∈ Ioo c (t : ℝ) ∧ ∃ hs : s ∈ I, F.IsIntrinsicAt ⟨s, hs⟩} with hSdef
  have hS : ∀ τ : ℝ, 0 < τ → ∃ s ∈ S, (t : ℝ) - τ < s ∧ s < t := by
    intro τ hτ
    obtain ⟨s, hs1, hs2, hint⟩ := hai.exists_isIntrinsicAt_mem_Ioo hI
      ⟨c, φ.times_subset hc, hct⟩ (lt_min hτ (sub_pos.2 hct))
    have h1 : (t : ℝ) - min τ ((t : ℝ) - c) ≥ c := by
      have := min_le_right τ ((t : ℝ) - c); linarith
    have h2 : (t : ℝ) - min τ ((t : ℝ) - c) ≥ (t : ℝ) - τ := by
      have := min_le_left τ ((t : ℝ) - c); linarith
    exact ⟨s, ⟨⟨by linarith, hs2⟩, s.2, hint⟩, by linarith, hs2⟩
  -- the pair distances
  set δ : ℝ → φ.Carrier → φ.Carrier → ℝ≥0∞ := fun s a b =>
    if hs : s ∈ φ.times then edist (φ.slice ⟨s, hs⟩ a) (φ.slice ⟨s, hs⟩ b) else 0 with hδdef
  have hvar : ∀ s ∈ S, c < s → s < t →
      ∫⁻ a, ∫⁻ b, δ s a b ^ 2 ∂densityMeasure φ.metric v s ∂densityMeasure φ.metric v s ≤
        ENNReal.ofReal (H * ((t : ℝ) - s)) := by
    intro s hsS hcs hst
    have hs : s ∈ Ioo c (t : ℝ) := ⟨hcs, hst⟩
    have hsφ : s ∈ φ.times := (hkt s hs).1
    have hδs : ∀ a b, δ s a b = edist (φ.slice ⟨s, hsφ⟩ a) (φ.slice ⟨s, hsφ⟩ b) :=
      fun a b => by simp [hδdef, hsφ]
    simp only [hδs]
    rw [hμ s hs]
    refine (lintegral_lintegral_edist_comap_le (hemb s hs) _).trans ?_
    have h := hH ⟨s, hsI s hs⟩ t hst.le (φ.slice ⟨t, ht⟩ p) (φ.slice ⟨t, ht⟩ p)
    rw [edist_self, zero_pow two_ne_zero, zero_add] at h
    exact h
  have hδ : ∀ s ∈ S, c < s → s < t → ∀ a b (ρ : ℝ),
      (∃ K, IsCompact K ∧ riemannianBallOf (φ.metric s) a ρ ⊆ K) →
      δ s a b < ENNReal.ofReal ρ →
        riemannianEDistOf (φ.metric s) a b ≤ δ s a b := by
    rintro s ⟨hs, hsI', hint⟩ - - a b ρ hK hlt
    have hsφ : s ∈ φ.times := (hkt s hs).1
    have hδs : δ s a b = edist (φ.slice ⟨s, hsφ⟩ a) (φ.slice ⟨s, hsφ⟩ b) := by
      simp [hδdef, hsφ]
    rw [hδs] at hlt ⊢
    have hacc : IsLeftAccumulationTime I (⟨s, hsI'⟩ : I) :=
      isLeftAccumulationTime_of_leftOpen hI hIl hsI'
    obtain ⟨q, hq, hd⟩ := φ.chartBallsAgreeAt_of_isIntrinsicAt hacc hint a ρ hsφ ρ le_rfl hK
      (φ.slice ⟨s, hsφ⟩ b) hlt
    rw [φ.injective_slice ⟨s, hsφ⟩ hq] at hd
    exact hd.le
  have hmain := four_mul_finrank_le_of_chart_variance (M := φ.Carrier) hct htd
    (φ.metricFamilySmoothOn_of_mem hc hd) hv hv0 hmass hconc hS H.coe_nonneg hvar hδ
  rwa [finrank_euclideanSpace_fin] at hmain

/-- **`4 dim φ ≤ H` for a regular chart with K at one interior time** (journal Proposition 9.18,
chart form). Let `X` be an `H`-concentrated, almost always intrinsic metric flow over a left-open
interval, `φ` a regular chart, `p` a point of its manifold and `t ∈ I` a time in the interior of
the chart interval at which K holds. Then `4 dim φ ≤ H`. -/
theorem RegularChart.four_mul_dim_le (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart)
    (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ))
    (hK : φ.WorldlineKernelConcentration p t ht) : (4 * φ.dim : ℝ) ≤ H := by
  obtain ⟨c, d, hc, hd, hct, htd⟩ := φ.exists_mem_times_lt_lt htn
  exact φ.four_mul_dim_le_of_eventually_le hI hIl hH hai p t ht htn fun V hV ε hε =>
    hK.eventually_le_densityMeasure hI hIl hc hd hct htd hV hε

end Chart

section Proposition

/-- A neighbourhood in `I` of a time of a left-open, order-connected `I` contains an interior
time of `ℝ` below it, which lies in `I`. -/
theorem exists_mem_nhds_of_mem_nhdsWithin (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {A : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hA : A ∈ 𝓝[I] t₀) :
    ∃ t₁ ∈ I, t₁ ∈ A ∧ A ∈ 𝓝 t₁ := by
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhdsWithin_iff.1 hA
  obtain ⟨r, hr, hrt⟩ := hIl t₀ ht₀
  set a := max r (t₀ - ε) with hadef
  have hat : a < t₀ := max_lt hrt (by linarith)
  have hsub : Ioo a t₀ ⊆ A := fun s hs => hεA ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right r (t₀ - ε), hs.1, hs.2], hI.out hr ht₀
      ⟨(le_max_left _ _).trans hs.1.le, hs.2.le⟩⟩
  set t₁ := (a + t₀) / 2 with ht₁def
  have ht₁ : t₁ ∈ Ioo a t₀ := ⟨by rw [ht₁def]; linarith, by rw [ht₁def]; linarith⟩
  exact ⟨t₁, hI.out hr ht₀ ⟨(le_max_left _ _).trans ht₁.1.le, ht₁.2.le⟩, hsub ht₁,
    Filter.mem_of_superset (Ioo_mem_nhds ht₁.1 ht₁.2) hsub⟩

/-- **Journal Proposition 9.18.** Let `X` be an `H`-concentrated, almost always intrinsic metric
flow over a left-open interval `I` (order-connected, without least element), satisfying K at the
interior points of its regular charts. Then every regular point `x` with a regular chart of
dimension `n` has `4 n ≤ H`, that is `n ≤ H/4`. -/
theorem HasLocalDimension.four_mul_le (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (hK : ∀ (φ : F.RegularChart) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times),
      φ.times ∈ 𝓝 (t : ℝ) → φ.WorldlineKernelConcentration p t ht)
    {x : F.SpaceTime} {n : ℕ} (hx : F.HasLocalDimension x n) : (4 * n : ℝ) ≤ H := by
  obtain ⟨φ, rfl, hφ, ⟨p, -⟩, -⟩ := hx
  obtain ⟨t₁, ht₁I, ht₁, ht₁n⟩ := exists_mem_nhds_of_mem_nhdsWithin hI hIl x.time.2 hφ
  exact φ.four_mul_dim_le hI hIl hH hai p ⟨t₁, ht₁I⟩ ht₁ ht₁n (hK φ p _ ht₁ ht₁n)

/-- **Proposition 9.18 for the local dimension**: `4 dim x ≤ H` at every regular point. -/
theorem four_mul_localDimension_le (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (hK : ∀ (φ : F.RegularChart) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times),
      φ.times ∈ 𝓝 (t : ℝ) → φ.WorldlineKernelConcentration p t ht)
    {x : F.SpaceTime} (hx : x ∈ F.regularPart) : (4 * F.localDimension x : ℝ) ≤ H :=
  (IsRegularPoint.hasLocalDimension_localDimension hx).four_mul_le hI hIl hH hai hK

/-- **The dimension of a regular chart is at most `⌊H/4⌋`** when K holds at one interior time. -/
theorem RegularChart.dim_le_floor (hI : I.OrdConnected) (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (φ : F.RegularChart)
    (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ))
    (hK : φ.WorldlineKernelConcentration p t ht) : φ.dim ≤ ⌊(H : ℝ) / 4⌋₊ := by
  have h := φ.four_mul_dim_le hI hIl hH hai p t ht htn hK
  exact Nat.le_floor (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith)

/-- **A uniform dimension bound for a family of flows**: if every member of a family of metric
flows over `I` is `H`-concentrated and almost always intrinsic, then every regular chart of every
member with K at one interior time has dimension at most `⌊H/4⌋`, uniformly in the family, for
example along a sequence. -/
theorem RegularChart.dim_le_floor_of_family (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {ι : Type*} {Fs : ι → MetricFlow.{u} I} {H : ℝ≥0}
    (hH : ∀ i, (Fs i).IsHConcentrated H) (hai : ∀ i, (Fs i).IsAlmostAlwaysIntrinsic) (i : ι)
    (φ : (Fs i).RegularChart) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times)
    (htn : φ.times ∈ 𝓝 (t : ℝ)) (hK : φ.WorldlineKernelConcentration p t ht) :
    φ.dim ≤ ⌊(H : ℝ) / 4⌋₊ :=
  φ.dim_le_floor hI hIl (hH i) (hai i) p t ht htn hK

end Proposition

end Bamler.MetricFlow

end
