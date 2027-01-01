/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBound

/-!
# Journal Proposition 9.18 without the mass input

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.18 (`Prop_H_dim_bound`): for an `H`-concentrated, almost always intrinsic metric flow
over a left-open interval, `dim x ≤ H/4` at every regular point. Module
`RegularPartDimensionBound` proves it from concentration of `ν_{x;s}` near the worldline
(`RegularChart.four_mul_dim_le_of_eventually_le`), supplied there by the mass input K. Here that
concentration, in the fixed-neighbourhood form the proof uses, is **proved**, so Proposition 9.18
holds with no unproved input.

## Concentration near the worldline

Let `t` be an interior time of the chart interval, `x = φ_t(p)` and `V` a neighbourhood of `p`.
- **At intrinsic times** (`RegularChart.exists_le_densityMeasure_of_isIntrinsicAt`): for an
  `H`-center `z_s ∈ X_s` of `x`, `ν_{x;s}(B(z_s, r)ᶜ) ≤ H (t - s) / r²` (Chebyshev,
  `kernel_compl_ball_le_of_isHCenter`); `H`-centers converge to `x`, so `z_s = φ_s(q_s)` with
  `q_s` near `p` (Air S5(i), `eventually_exists_slice_eq_of_isHCenter`); at an intrinsic time
  chart balls agree (Air S6), so `B(z_s, r) = φ_s(B_{g'_s}(q_s, r))`, and the uniform chart
  distance comparison puts `B_{g'_s}(q_s, r)` inside `V` (`exists_riemannianBallOf_subset_of_mem`).
  Hence `ν_{x;s}(φ_s(V)) ≥ 1 - H (t - s) / r²`.
- **At all times** (`RegularChart.eventually_le_densityMeasure_of_isHConcentrated`): the pairing of
  `ν_{x;s}` with a bump `ψ` supported in `V` is continuous in `s` (the IC-34 pairing identity) and
  at least `1 - ε` at the intrinsic times, which are dense; so it is at least `1 - ε` at every
  nearby time, and `ν_{x;s}(φ_s(V)) ≥ ∫ ψ dν_{x;s}`.

This uses neither Lemma 9.19 nor Proposition 9.17(c): only `H`-concentration, the convergence of
`H`-centers and the intrinsic-time ball agreement. Bamler needs Lemma 9.19(a) because his blow-up
argument requires concentration at the parabolic scale `√(t - s)`; the direct second-moment
argument needs it only at a fixed scale.

## Main results

- `RegularChart.four_mul_dim_le_of_isHConcentrated`: `4 dim φ ≤ H` for every regular chart with
  an interior time.
- `HasLocalDimension.four_mul_le_of_isHConcentrated`: **Proposition 9.18**.
- `four_mul_localDimension_le_of_isHConcentrated`, `RegularChart.dim_le_floor_of_isHConcentrated`,
  `RegularChart.dim_le_floor_of_family_of_isHConcentrated`: the corollaries.
-/

open Set Filter MeasureTheory Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.BlowUp
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] borelOf

/-- **A lower bound on a dense set extends by continuity**: if `P` is continuous on `(a, b)` and
every nonempty open subinterval contains a point where `P ≥ c₀`, then `P ≥ c₀` on `(a, b)`. -/
theorem le_of_forall_exists_le_of_continuousOn {P : ℝ → ℝ} {a b c₀ : ℝ}
    (hP : ContinuousOn P (Ioo a b))
    (hD : ∀ a' b', a ≤ a' → a' < b' → b' ≤ b → ∃ s ∈ Ioo a' b', c₀ ≤ P s) {σ : ℝ}
    (hσ : σ ∈ Ioo a b) : c₀ ≤ P σ := by
  by_contra hlt
  rw [not_le] at hlt
  have hev : ∀ᶠ y in 𝓝 σ, P y < c₀ :=
    (hP.continuousAt (Ioo_mem_nhds hσ.1 hσ.2)).eventually (gt_mem_nhds hlt)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hab : max a (σ - η / 2) < min b (σ + η / 2) :=
    max_lt (lt_min (hσ.1.trans hσ.2) (by linarith [hσ.1]))
      (lt_min (by linarith [hσ.2]) (by linarith))
  obtain ⟨s, hs, hcs⟩ := hD (max a (σ - η / 2)) (min b (σ + η / 2)) (le_max_left _ _) hab
    (min_le_left _ _)
  have h1 : σ - η / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
  have h2 : s < σ + η / 2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
  have := hball (show dist s σ < η by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith

namespace RegularChart

variable (φ : F.RegularChart)

/-- **Concentration near the worldline at intrinsic times.** For an `H`-concentrated metric flow
over a left-open interval, a regular chart `φ`, an interior time `t` of its interval, `x = φ_t(p)`,
a neighbourhood `V` of `p` and `ε > 0`, there is `τ > 0` such that at every intrinsic time
`s ∈ (t - τ, t)` the pulled-back kernel `φ_s^* ν_{x;s}` gives mass at least `1 - ε` to `V`. -/
theorem exists_le_densityMeasure_of_isIntrinsicAt (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H) (p : φ.Carrier)
    (t : I) (ht : (t : ℝ) ∈ φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ)) {V : Set φ.Carrier}
    (hV : V ∈ 𝓝 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, 0 < τ ∧ ∀ s (hsI : s ∈ I), s ∈ Ioo ((t : ℝ) - τ) t → F.IsIntrinsicAt ⟨s, hsI⟩ →
      ENNReal.ofReal (1 - ε) ≤
        densityMeasure φ.metric (φ.kernelDensity (φ.toSpaceTime (p, ⟨t, ht⟩))) s V := by
  classical
  set x := φ.toSpaceTime (p, ⟨t, ht⟩) with hx
  obtain ⟨c, d, hc, hd, hct, htd⟩ := φ.exists_mem_times_lt_lt htn
  have hcd : c ≤ d := (hct.trans htd).le
  obtain ⟨W, hWo, hWV, U₀, hU₀, K, hK, r, hr, τg, hτg, hball⟩ :=
    exists_riemannianBallOf_subset_of_mem hcd
      (φ.metricFamilySmoothOn_of_mem hc hd c d hcd le_rfl le_rfl) hct htd p hV
  -- `H`-centers along times approaching `t` from below
  let α := {s : ℝ // s ∈ I ∧ s < t}
  let sα : α → I := fun i => ⟨i.1, i.2.1⟩
  have hsα : ∀ i, sα i ≤ t := fun i => Subtype.mk_le_mk.2 i.2.2.le
  set l : Filter α := Filter.comap (fun i : α => i.1) (𝓝[<] (t : ℝ)) with hl
  have hlim : Tendsto (fun i => (sα i : ℝ)) l (𝓝 (t : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  choose z hz using fun i => F.exists_isHCenter hH (sα i) t (hsα i) (φ.slice ⟨t, ht⟩ p)
  have hev := φ.eventually_exists_slice_eq_of_isHCenter ht hU₀ hsα hlim hz
  obtain ⟨T, hT, hTsub⟩ := Filter.mem_comap.1 hev
  obtain ⟨l₀, hl₀, hl₀T⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
  have hl₀t : l₀ < t := hl₀
  set τ := min (min ((t : ℝ) - l₀) τg) (min ((t : ℝ) - c) (ε * r ^ 2 / (H + 1))) with hτdef
  have hτ : 0 < τ := lt_min (lt_min (by linarith) hτg)
    (lt_min (by linarith) (by positivity))
  refine ⟨τ, hτ, fun s hsI hs hint => ?_⟩
  have hτ1 : τ ≤ (t : ℝ) - l₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ τg := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ (t : ℝ) - c := (min_le_right _ _).trans (min_le_left _ _)
  have hτ4 : τ ≤ ε * r ^ 2 / (H + 1) := (min_le_right _ _).trans (min_le_right _ _)
  set i : α := ⟨s, hsI, hs.2⟩ with hi_def
  obtain ⟨hi, q, hqU, hqz⟩ : ∃ (hi : (sα i : ℝ) ∈ φ.times) (q : φ.Carrier), q ∈ U₀ ∧
      φ.slice ⟨sα i, hi⟩ q = z i :=
    hTsub (hl₀T ⟨by linarith [hs.1], hs.2⟩)
  have hsφ : s ∈ φ.times := hi
  -- the chart ball around `q`
  have hballs : riemannianBallOf (φ.metric s) q r ⊆ W ∩ K :=
    hball s ⟨by linarith [hs.1], by linarith [hs.2]⟩ q hqU
  have hacc : IsLeftAccumulationTime I (⟨s, hsI⟩ : I) :=
    isLeftAccumulationTime_of_leftOpen hI hIl hsI
  have himg := (φ.chartBallsAgreeAt_of_isIntrinsicAt hacc hint q r).image_riemannianBallOf hsφ
    le_rfl hK fun a ha => (hballs ha).2
  -- the mass of the metric ball around the `H`-center
  have hzq : φ.slice ⟨s, hsφ⟩ q = z i := hqz
  rw [hzq] at himg
  set ν := F.kernel ⟨s, hsI⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p) with hνdef
  have hcompl : ν (Metric.ball (z i) r)ᶜ ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) / ENNReal.ofReal r ^ 2 :=
    F.kernel_compl_ball_le_of_isHCenter (sα i) t (hsα i) (hz i) hr
  have hsmall : (H : ℝ) * ((t : ℝ) - s) / r ^ 2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (t : ℝ) - s < ε * r ^ 2 / (H + 1) := by linarith [hs.1]
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : (H : ℝ) * ((t : ℝ) - s) ≤ ((t : ℝ) - s) * (H + 1) := by
      nlinarith [H.coe_nonneg, hs.2]
    linarith
  have hcompl' : ν (Metric.ball (z i) r)ᶜ ≤ ENNReal.ofReal ε := by
    refine hcompl.trans ?_
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal hsmall
  have hmassball : ENNReal.ofReal (1 - ε) ≤ ν (Metric.ball (z i) r) := by
    have hsum := prob_compl_eq_one_sub (μ := ν) (s := Metric.ball (z i) r)
      Metric.isOpen_ball.measurableSet
    have hle : ν (Metric.ball (z i) r) ≤ 1 := prob_le_one
    have h1 : 1 - ν (Metric.ball (z i) r) ≤ ENNReal.ofReal ε := hsum ▸ hcompl'
    rcases le_or_gt ε 1 with hε1 | hε1
    · have e1 : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
        rw [← ENNReal.ofReal_add (by linarith) hε.le, sub_add_cancel, ENNReal.ofReal_one]
      have h2 : 1 ≤ ν (Metric.ball (z i) r) + ENNReal.ofReal ε := tsub_le_iff_left.1 h1
      rw [← e1] at h2
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact bot_le
  -- transfer to the chart
  have hkt : s ∈ φ.kernelTimes x.time :=
    φ.mem_kernelTimes_of_mem_Ioo hc ht ⟨by linarith [hs.1], hs.2⟩
  have hμ : densityMeasure φ.metric (φ.kernelDensity x) s =
      Measure.comap (φ.slice ⟨s, hsφ⟩) ν :=
    (φ.comap_kernel_eq_withDensity_kernelDensity x hkt).symm
  have hemb := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hsφ⟩ hacc
  rw [hμ]
  calc ENNReal.ofReal (1 - ε) ≤ ν (Metric.ball (z i) r) := hmassball
    _ = ν (φ.slice ⟨s, hsφ⟩ '' riemannianBallOf (φ.metric s) q r) := by rw [himg]
    _ ≤ ν (φ.slice ⟨s, hsφ⟩ '' W) := measure_mono (image_mono fun a ha => (hballs ha).1)
    _ = Measure.comap (φ.slice ⟨s, hsφ⟩) ν W := (hemb.comap_apply _ W).symm
    _ ≤ Measure.comap (φ.slice ⟨s, hsφ⟩) ν V := measure_mono hWV

/-- **Concentration near the worldline at all times.** For an `H`-concentrated, almost always
intrinsic metric flow over a left-open interval, a regular chart `φ` and an interior time `t` of
its interval, the pulled-back kernel `φ_s^* ν_{x;s}` (`x = φ_t(p)`) eventually gives mass at least
`1 - ε` to every neighbourhood of `p` as `s ↗ t`. This is the hypothesis of
`four_mul_dim_le_of_eventually_le`, proved. -/
theorem eventually_le_densityMeasure_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times)
    (htn : φ.times ∈ 𝓝 (t : ℝ)) :
    ∀ V ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] (t : ℝ), ENNReal.ofReal (1 - ε) ≤
      densityMeasure φ.metric (φ.kernelDensity (φ.toSpaceTime (p, ⟨t, ht⟩))) s V := by
  intro V hV ε hε
  have : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  set x := φ.toSpaceTime (p, ⟨t, ht⟩) with hx
  set v := φ.kernelDensity x with hvdef
  obtain ⟨c, d, hc, hd, hct, htd⟩ := φ.exists_mem_times_lt_lt htn
  have hkt : ∀ s ∈ Ioo c (t : ℝ), s ∈ φ.kernelTimes x.time := fun s hs =>
    φ.mem_kernelTimes_of_mem_Ioo hc ht hs
  have hv : ∀ a b, c < a → a ≤ b → b < t → IsConjugateHeatOn φ.metric a b v :=
    fun a b ha hab hb => φ.isConjugateHeatOn_kernelDensity x (hkt a ⟨ha, hab.trans_lt hb⟩)
      (hkt b ⟨ha.trans_le hab, hb⟩) hab
  have hv0 : ∀ s ∈ Ioo c (t : ℝ), ∀ y, 0 ≤ v s y := fun s hs y =>
    φ.kernelDensity_nonneg x (hkt s hs) y
  have hsI : ∀ s ∈ Ioo c (t : ℝ), s ∈ I := fun s hs => φ.times_subset (hkt s hs).1
  have hmass : ∀ s ∈ Ioo c (t : ℝ), densityMeasure φ.metric v s univ ≤ 1 := by
    intro s hs
    have hμ : densityMeasure φ.metric v s = Measure.comap (φ.slice ⟨s, (hkt s hs).1⟩)
        (F.kernel ⟨s, hsI s hs⟩ t hs.2.le (φ.slice ⟨t, ht⟩ p)) :=
      (φ.comap_kernel_eq_withDensity_kernelDensity x (hkt s hs)).symm
    rw [hμ, (φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, (hkt s hs).1⟩
        (isLeftAccumulationTime_of_leftOpen hI hIl (hsI s hs))).comap_apply]
    exact prob_le_one
  -- a bump inside `V` and an open neighbourhood where it is `1`
  obtain ⟨ψ, -, hψV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 φ.dim) p).mem_iff.1 hV
  have hψ1 : {a | ψ a = 1} ∈ 𝓝 p := by
    filter_upwards [ψ.eventuallyEq_one] with a ha using ha
  obtain ⟨V₁, hV₁sub, hV₁o, hpV₁⟩ := mem_nhds_iff.1 hψ1
  obtain ⟨τ, hτ, hint⟩ := φ.exists_le_densityMeasure_of_isIntrinsicAt hI hIl hH p t ht htn
    (hV₁o.mem_nhds hpV₁) hε
  set a := max c ((t : ℝ) - τ) with hadef
  have hat : a < t := max_lt hct (by linarith)
  have hca : ∀ σ ∈ Ioo a (t : ℝ), σ ∈ Ioo c (t : ℝ) := fun σ hσ =>
    ⟨lt_of_le_of_lt (le_max_left _ _) hσ.1, hσ.2⟩
  have hfin : ∀ σ ∈ Ioo c (t : ℝ), IsFiniteMeasure (densityMeasure φ.metric v σ) := fun σ hσ =>
    ⟨(hmass σ hσ).trans_lt ENNReal.one_lt_top⟩
  have hψint : ∀ σ ∈ Ioo c (t : ℝ), Integrable ψ (densityMeasure φ.metric v σ) := by
    intro σ hσ
    have := hfin σ hσ
    exact Integrable.of_bound ψ.continuous.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg ψ.nonneg]; exact ψ.le_one)
  -- the pairing with `ψ` is continuous
  have hcont : ContinuousOn (fun σ => ∫ y, ψ y ∂densityMeasure φ.metric v σ) (Ioo a (t : ℝ)) :=
    fun σ hσ => (hasDerivAt_integral_densityMeasure htd (φ.metricFamilySmoothOn_of_mem hc hd)
      hv hv0 ψ.contMDiff ψ.hasCompactSupport (hca σ hσ)).continuousAt.continuousWithinAt
  -- it is at least `1 - ε` at intrinsic times, hence everywhere on `(a, t)`
  have hlow : ∀ σ ∈ Ioo a (t : ℝ), 1 - ε ≤ ∫ y, ψ y ∂densityMeasure φ.metric v σ := by
    intro σ hσ
    refine le_of_forall_exists_le_of_continuousOn hcont (fun a' b' ha' hab' hb' => ?_) hσ
    have hcb' : c < b' := lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt ha' hab')
    have hb'I : b' ∈ I := hI.out (φ.times_subset hc) t.2 ⟨hcb'.le, hb'⟩
    obtain ⟨s', hs1, hs2, hsint⟩ := hai.exists_isIntrinsicAt_mem_Ioo hI (t := ⟨b', hb'I⟩)
      ⟨c, φ.times_subset hc, hcb'⟩ (sub_pos.2 hab')
    have hsmem : (s' : ℝ) ∈ Ioo a' b' := ⟨by simp only at hs1; linarith, hs2⟩
    set s := (s' : ℝ) with hsdef
    have hs : s ∈ I := s'.2
    have hsat : s ∈ Ioo a (t : ℝ) := ⟨ha'.trans_lt hsmem.1, hsmem.2.trans_le hb'⟩
    refine ⟨s, hsmem, ?_⟩
    have hsc := hca s hsat
    have := hfin s hsc
    have hm := hint s hs ⟨lt_of_le_of_lt (le_max_right _ _) hsat.1, hsat.2⟩ hsint
    have h1 : ∫ y in V₁, ψ y ∂densityMeasure φ.metric v s =
        (densityMeasure φ.metric v s).real V₁ := by
      rw [setIntegral_congr_fun hV₁o.measurableSet (g := fun _ => (1 : ℝ))
        (fun y hy => hV₁sub hy), setIntegral_const, smul_eq_mul, mul_one]
    have h2 := setIntegral_le_integral (s := V₁) (hψint s hsc) (ae_of_all _ fun y => ψ.nonneg)
    have h3 : 1 - ε ≤ (densityMeasure φ.metric v s).real V₁ := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hm
    linarith
  filter_upwards [Ioo_mem_nhdsLT hat] with σ hσ
  have hσc := hca σ hσ
  have := hfin σ hσc
  calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (∫ y, ψ y ∂densityMeasure φ.metric v σ) :=
        ENNReal.ofReal_le_ofReal (hlow σ hσ)
    _ = ∫⁻ y, ENNReal.ofReal (ψ y) ∂densityMeasure φ.metric v σ :=
        ofReal_integral_eq_lintegral_ofReal (hψint σ hσc) (ae_of_all _ fun y => ψ.nonneg)
    _ ≤ ∫⁻ y, (tsupport ψ).indicator 1 y ∂densityMeasure φ.metric v σ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ tsupport ψ
        · rw [indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ψ.le_one
        · rw [image_eq_zero_of_notMem_tsupport hy, ENNReal.ofReal_zero]
          exact bot_le
    _ = densityMeasure φ.metric v σ (tsupport ψ) :=
        lintegral_indicator_one (isClosed_tsupport _).measurableSet
    _ ≤ densityMeasure φ.metric v σ V := measure_mono hψV

/-- **`4 dim φ ≤ H` for every regular chart** (journal Proposition 9.18, chart form, no unproved
input): `X` `H`-concentrated and almost always intrinsic over a left-open interval, `φ` a regular
chart whose interval has an interior time in `I`. -/
theorem four_mul_dim_le_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times)
    (htn : φ.times ∈ 𝓝 (t : ℝ)) : (4 * φ.dim : ℝ) ≤ H :=
  φ.four_mul_dim_le_of_eventually_le hI hIl hH hai p t ht htn
    (φ.eventually_le_densityMeasure_of_isHConcentrated hI hIl hH hai p t ht htn)

/-- **The dimension of a regular chart is at most `⌊H/4⌋`** (no unproved input). -/
theorem dim_le_floor_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times)
    (htn : φ.times ∈ 𝓝 (t : ℝ)) : φ.dim ≤ ⌊(H : ℝ) / 4⌋₊ := by
  have h := φ.four_mul_dim_le_of_isHConcentrated hI hIl hH hai p t ht htn
  exact Nat.le_floor (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith)

end RegularChart

/-- **Journal Proposition 9.18** (no unproved input). Let `X` be an `H`-concentrated, almost
always intrinsic metric flow over a left-open interval `I` (order-connected, without least
element). Every regular point `x` with a regular chart of dimension `n` has `4 n ≤ H`, that is
`n ≤ H/4`. -/
theorem HasLocalDimension.four_mul_le_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) {x : F.SpaceTime} {n : ℕ} (hx : F.HasLocalDimension x n) :
    (4 * n : ℝ) ≤ H := by
  obtain ⟨φ, rfl, hφ, ⟨p, -⟩, -⟩ := hx
  obtain ⟨t₁, ht₁I, ht₁, ht₁n⟩ := exists_mem_nhds_of_mem_nhdsWithin hI hIl x.time.2 hφ
  exact φ.four_mul_dim_le_of_isHConcentrated hI hIl hH hai p ⟨t₁, ht₁I⟩ ht₁ ht₁n

/-- **Proposition 9.18 for the local dimension** (no unproved input): `4 dim x ≤ H` at every
regular point. -/
theorem four_mul_localDimension_le_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hai : F.IsAlmostAlwaysIntrinsic) {x : F.SpaceTime} (hx : x ∈ F.regularPart) :
    (4 * F.localDimension x : ℝ) ≤ H :=
  (IsRegularPoint.hasLocalDimension_localDimension hx).four_mul_le_of_isHConcentrated hI hIl hH hai

/-- **A uniform dimension bound for a family of flows** (no unproved input): every regular chart,
with an interior time, of every member of a family of `H`-concentrated, almost always intrinsic
metric flows over `I` has dimension at most `⌊H/4⌋` (for instance along a sequence). -/
theorem RegularChart.dim_le_floor_of_family_of_isHConcentrated (hI : I.OrdConnected)
    (hIl : ∀ s ∈ I, ∃ r ∈ I, r < s) {ι : Type*} {Fs : ι → MetricFlow.{u} I} {H : ℝ≥0}
    (hH : ∀ i, (Fs i).IsHConcentrated H) (hai : ∀ i, (Fs i).IsAlmostAlwaysIntrinsic) (i : ι)
    (φ : (Fs i).RegularChart) (p : φ.Carrier) (t : I) (ht : (t : ℝ) ∈ φ.times)
    (htn : φ.times ∈ 𝓝 (t : ℝ)) : φ.dim ≤ ⌊(H : ℝ) / 4⌋₊ :=
  φ.dim_le_floor_of_isHConcentrated hI hIl (hH i) (hai i) p t ht htn

end Bamler.MetricFlow

end
