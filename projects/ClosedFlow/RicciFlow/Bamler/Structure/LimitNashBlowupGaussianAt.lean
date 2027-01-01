/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashCenterBallGaussianAt
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBound
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBBridge
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-! # The blow-up step at a regular limit point, over one smooth chart child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c), the blow-up
step l.5317–5325. `limitNashBlowupGaussianAt_of_child` proves
`LimitNashBlowupGaussianAtStatement n` (`LimitNashCenterBallGaussianAt.lean`) over one child,
`ChartKernelGaussianAsymptoticsStatement`, which is pure smooth analysis on one manifold: the
small-time Gaussian asymptotics, at its base point, of a nonnegative conjugate heat solution of a
smooth Ricci flow chart, with mass at most `1` concentrating at the base point at the parabolic
rate. It mentions no metric flow and no limit.

The transfer (proved) works in one regular chart `φ` at `x = φ_t(p)`, with `w = φ_s(p)`,
`s = t - τ`, and the kernel density `v` of `ν_{x;·}` read in `φ`:

* the mass at most `1` and the conjugate heat equation of `v` are condition (5) of the chart;
* the concentration at rate `D √(t - s)` is Lemma 9.19(a) in its Markov form
  (`RegularChart.exists_kernel_image_ball_ge_one_sub`), whose hypotheses come from a curvature
  bound on a compact chart slab (`RegularChart.kernelSpeed_hyps_of_curvDerivNorm_le`); the limit
  flow is `H_n`-concentrated and almost always intrinsic (Theorem 8.3);
* metric balls `B(w, ρ)` of small radius are the images `φ_s(B_{g'_s}(p, ρ))`, with
  `d_s(w, φ_s q) = d_{g'_s}(p, q)` there: Proposition 9.17(c)
  (`regularBallsAgree_of_isHConcentrated`) and the chart bridge
  `RegularChart.chartBallsAgreeAt_of_regularBallsAgreeAt`;
* on the chart image, `f_x ∘ φ_s = -log v_s - (n/2) log(4πτ)`
  (`regularPartHeatKernel_toSpaceTime_eq`), and integrals over the balls transfer along the
  measurable embedding `φ_s`, with `φ_s^* ν_{x;s} = v_s dg'_s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure exists_riemannianBallOf_subset_of_mem)
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The smooth child -/

/-- **Child: small-time Gaussian asymptotics of a concentrating conjugate heat solution at its
base point** (Bamler III, proof of `Thm_NN_in_limit` (c), l.5317–5325, in one smooth chart).
Let `(M, g_s)` be an `m`-dimensional smooth Ricci flow on an interval `J` that is a neighbourhood
of `t`, `p ∈ M`, and `v ≥ 0` a classical solution of the conjugate heat equation on
`M × (J ∩ (-∞, t))` with `∫ v_s dg_s ≤ 1`, concentrating at `p` at the parabolic rate: for every
`ε > 0` there is `D` with `∫_{B_{g_s}(p, D √(t - s))} v_s dg_s ≥ 1 - ε` for `s` close to `t`.
Then for all `R, ε > 0` and small `τ = t - s > 0`:
1. on `B_{g_s}(p, R√τ)`, `v_s > 0` and `|-log v_s - (m/2) log(4πτ) - d_{g_s}(p, ·)²/(4τ)| ≤ ε`;
2. `∫_{B_{g_s}(p, √(8mτ))} v_s dg_s ≥ 1/2`;
3. `∫_{B_{g_s}(p, R√τ)} d_{g_s}(p, ·)²/(4τ) v_s dg_s ≥ gaussTruncMoment m R - ε`.

*Why true.* Rescale parabolically around `(p, t)` by `τ^{-1/2}` in normal coordinates of
`g_t`: the metrics converge smoothly to the flat metric and `d_{g_s}(p, ·)/√τ` to `|·|`, uniformly
on compact sets, since `g` is smooth on a neighbourhood of `t`. The local mean value inequality
with mass `≤ 1` bounds `τ^{n/2} v` locally, so the rescaled solutions subconverge locally smoothly
to a nonnegative backward heat solution `u` on `ℝ^m × ℝ_-` with mass `≤ 1`; the concentration
hypothesis passes to `u` (closed balls) and says `u(·, σ) → δ_0` as `σ ↗ 0` with mass `1`.
By Widder's uniqueness for nonnegative heat solutions, `u` is the Gaussian
`(4π|σ|)^{-m/2} e^{-|y|²/(4|σ|)}`, so the whole family converges. Local uniform convergence to a
positive limit gives 1; integrating the Gaussian `N(0, 2 I_m)` gives 3 (the sphere is null) and,
by Chebyshev, mass `≥ 1 - 2m/(8m) = 3/4 > 1/2` on `B(0, √(8m))`, which is 2. `m > 0` is needed for
2 (the ball of radius `0` is empty). -/
def ChartKernelGaussianAsymptoticsStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ R ε : ℝ, 0 < ε → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      (∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ), 0 < v (t - τ) q ∧
        |-Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) -
          (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ)| ≤ ε) ∧
      ENNReal.ofReal (1 / 2) ≤ densityMeasure g v (t - τ)
        (riemannianBallOf (g (t - τ)) p (Real.sqrt (8 * m * τ))) ∧
      gaussTruncMoment m R - ε ≤ ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
        (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ) ∂densityMeasure g v (t - τ)

/-! ## Measure transport along a measurable embedding -/

/-- The restriction of `μ` to `e(A)` is the push-forward of the restriction of `e^* μ` to `A`. -/
theorem restrict_image_eq_map_restrict_comap {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {e : α → β} (he : MeasurableEmbedding e) (μ : Measure β) (A : Set α) :
    μ.restrict (e '' A) = ((μ.comap e).restrict A).map e := by
  calc μ.restrict (e '' A) = (μ.restrict (range e)).restrict (e '' A) := by
        rw [Measure.restrict_restrict_of_subset (image_subset_range e A)]
    _ = ((μ.comap e).map e).restrict (e '' A) := by rw [he.map_comap]
    _ = ((μ.comap e).restrict (e ⁻¹' (e '' A))).map e := he.restrict_map _ _
    _ = _ := by rw [he.injective.preimage_image]

/-! ## Chart facts -/

section Chart

variable {I : Set ℝ} {F : MetricFlow.{0} I}

/-- Chart times below a chart time `t` are kernel times at `t`. -/
theorem chart_mem_kernelTimes (φ : F.RegularChart) {t s : ℝ} (ht : t ∈ φ.times)
    (hs : s ∈ φ.times) (hst : s < t) : s ∈ φ.kernelTimes t :=
  ⟨hs, hst, (s + t) / 2, φ.ordConnected_times.out hs ht ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-- Chart balls are measurable. -/
theorem chart_measurableSet_ball (φ : F.RegularChart) (s : ℝ) (p : φ.Carrier) (ρ : ℝ) :
    MeasurableSet (riemannianBallOf (φ.metric s) p ρ) := by
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf φ.Carrier
  refine (isOpen_lt ?_ continuous_const).measurableSet
  unfold riemannianEDistOf
  exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (φ.metric s) p

/-- The image of a chart ball lies in the metric ball of the same radius. -/
theorem chart_image_ball_subset (φ : F.RegularChart) (s : φ.times) (p : φ.Carrier) (ρ : ℝ) :
    φ.slice s '' riemannianBallOf (φ.metric s) p ρ ⊆ Metric.ball (φ.slice s p) ρ := by
  rintro _ ⟨q, hq, rfl⟩
  rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
  exact (φ.edist_slice_le_riemannianEDistOf _ p q).trans_lt hq

/-- **Concentration of the kernel at the worldline at the parabolic rate** (Lemma 9.19(a) in
Markov form, `RegularChart.exists_kernel_image_ball_ge_one_sub`), read through the chart: at an
interior chart time `t`, for every `ε > 0` there are `D, τ₀ > 0` with
`∫_{B_{g'_s}(p, D √(t - s))} v_s dg'_s ≥ 1 - ε` for chart times `s ∈ (t - τ₀, t)`. The
hypotheses of Lemma 9.19(a) come from a curvature bound on a compact chart slab. -/
theorem chart_kernel_concentration (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ φ.times, (t : ℝ) - τ₀ < s →
      s < t → 1 - ENNReal.ofReal ε ≤ densityMeasure φ.metric
        (φ.kernelDensity (φ.toSpaceTime (p, t))) s
        (riemannianBallOf (φ.metric s) p (D * Real.sqrt (t - s))) := by
  intro ε hε
  obtain ⟨D, hD, hK⟩ := RegularChart.exists_kernel_image_ball_ge_one_sub φ.dim H hε
  obtain ⟨a₀, b, ha₀, hb, ha₀t, htb⟩ := φ.exists_mem_times_lt_lt htn
  obtain ⟨R₀, hR₀, hcpt, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (φ.metric b) p (univ_mem : (univ : Set φ.Carrier) ∈ 𝓝 p)
  obtain ⟨C₀, hC₀, hcurv⟩ :=
    φ.exists_curvDerivNorm_le_of_isCompact ha₀ hb (ha₀t.trans htb) hcpt
  set Λ₀ := slabDistortion φ.dim C₀ a₀ b with hΛ₀
  have hΛ₀1 : 1 ≤ Λ₀ := one_le_slabDistortion hC₀ (ha₀t.trans htb).le
  have hsΛ : 0 < Real.sqrt Λ₀ := Real.sqrt_pos.2 (by linarith)
  set r : ℝ := min (min (R₀ / Real.sqrt Λ₀) (1 / Real.sqrt (C₀ + 1)))
    (Real.sqrt ((t : ℝ) - a₀)) with hrdef
  have hr0 : 0 < r :=
    lt_min (lt_min (by positivity) (by positivity)) (Real.sqrt_pos.2 (by linarith))
  have hr2 : r ^ 2 ≤ (t : ℝ) - a₀ := by
    have h := pow_le_pow_left₀ hr0.le (min_le_right _ _ : r ≤ Real.sqrt ((t : ℝ) - a₀)) 2
    rwa [Real.sq_sqrt (by linarith)] at h
  set a : ℝ := (t : ℝ) - r ^ 2 with hadef
  have ha₀a : a₀ ≤ a := by linarith
  have hat : a < t := by have := pow_pos hr0 2; linarith
  have ha : a ∈ φ.times := φ.ordConnected_times.out ha₀ t.2 ⟨ha₀a, hat.le⟩
  have hab : a < b := hat.trans htb
  have hcurv' : ∀ s ∈ Icc a b, ∀ y ∈ riemannianClosedBallOf (φ.metric b) p R₀,
      CheegerGromovCompactness.curvDerivNorm 0 (φ.metric s) y ≤ C₀ := fun s hs =>
    hcurv s ⟨ha₀a.trans hs.1, hs.2⟩
  have hΛ : slabDistortion φ.dim C₀ a b ≤ Λ₀ := by
    rw [hΛ₀, slabDistortion, slabDistortion]
    apply Real.exp_le_exp.2
    have : 0 ≤ (φ.dim : ℝ) ^ 2 * C₀ := by positivity
    nlinarith
  have hrR : r * Real.sqrt (slabDistortion φ.dim C₀ a b) ≤ R₀ := by
    have h1 : r ≤ R₀ / Real.sqrt Λ₀ := (min_le_left _ _).trans (min_le_left _ _)
    calc r * Real.sqrt (slabDistortion φ.dim C₀ a b) ≤ (R₀ / Real.sqrt Λ₀) * Real.sqrt Λ₀ :=
          mul_le_mul h1 (Real.sqrt_le_sqrt hΛ) (Real.sqrt_nonneg _) (by positivity)
      _ = R₀ := div_mul_cancel₀ _ hsΛ.ne'
  have hrC : C₀ ≤ (r ^ 2)⁻¹ := by
    have h1 : r ≤ 1 / Real.sqrt (C₀ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hr2' : r ^ 2 ≤ 1 / (C₀ + 1) := by
      have h := pow_le_pow_left₀ hr0.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h
    have h := (le_one_div (pow_pos hr0 2) (by linarith : (0 : ℝ) < C₀ + 1)).1 hr2'
    rw [one_div] at h
    linarith
  obtain ⟨hc, hk⟩ := φ.kernelSpeed_hyps_of_curvDerivNorm_le ha hb hab hcpt hcurv' hrR hrC
    (t₂ := t) ⟨hat.le, htb.le⟩
  have hta : (t : ℝ) - a ≤ r ^ 2 := by rw [hadef]; linarith
  obtain ⟨τ₀, hτ₀, hτ⟩ := hK F hI hIl hH hai φ rfl p ⟨a, φ.times_subset ha⟩
    ⟨t, φ.times_subset t.2⟩ ha t.2 hat hr0 hta hc hk
  refine ⟨D, hD, τ₀, hτ₀, fun s hs hτs hst => ?_⟩
  have hsI : s ∈ I := φ.times_subset hs
  have he := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs⟩
    (isLeftAccumulationTime_of_leftOpen hI hIl hsI)
  have hdens := φ.comap_kernel_eq_withDensity_kernelDensity (φ.toSpaceTime (p, t))
    (chart_mem_kernelTimes φ t.2 hs hst)
  rw [densityMeasure, ← hdens, he.comap_apply]
  exact hτ ⟨s, hsI⟩ hs hst hτs

/-- **The transfer in one chart.** Let `X` be a metric flow over a left-open interval in which
Proposition 9.17(c) holds, `φ` an `n`-dimensional regular chart, `n > 0`, `x = φ_t(p)` at an
interior chart time `t`, and let the kernel density of `ν_{x;·}` concentrate at the parabolic
rate. Given the smooth child, the four conclusions of `LimitNashBlowupGaussianAtStatement` hold
at `x`, with `w = φ_s(p)`. -/
theorem chart_blowup_transfer (hK : ChartKernelGaussianAsymptoticsStatement)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hagree : F.RegularBallsAgree)
    {n : ℕ} (φ : F.RegularChart) (hdim : φ.dim = n) (hn : 0 < n) (p : φ.Carrier)
    (t : φ.times) (htn : φ.times ∈ 𝓝 (t : ℝ))
    (hconc : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ φ.times,
      (t : ℝ) - τ₀ < s → s < t → 1 - ENNReal.ofReal ε ≤ densityMeasure φ.metric
        (φ.kernelDensity (φ.toSpaceTime (p, t))) s
        (riemannianBallOf (φ.metric s) p (D * Real.sqrt (t - s))))
    (R₀ R ε : ℝ) (hε : 0 < ε) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ →
      ∀ hs : ((φ.toSpaceTime (p, t)).time : ℝ) - τ ∈ I,
        ∃ w : F.Slice ⟨_, hs⟩,
          1 / 2 ≤ (nashMeasure F (φ.toSpaceTime (p, t)) τ hτ.le hs).real
            (Metric.ball w (Real.sqrt (8 * n * τ))) ∧
          IntegrableOn (nashPotential F n (φ.toSpaceTime (p, t)) τ hs)
            (Metric.ball w (R * Real.sqrt τ)) (nashMeasure F (φ.toSpaceTime (p, t)) τ hτ.le hs) ∧
          (∀ y ∈ Metric.ball w (R * Real.sqrt τ),
            dist y w ^ 2 / (4 * τ) - ε ≤ nashPotential F n (φ.toSpaceTime (p, t)) τ hs y) ∧
          gaussTruncMoment n R₀ - ε ≤ ∫ y in Metric.ball w (R₀ * Real.sqrt τ),
            dist y w ^ 2 / (4 * τ) ∂nashMeasure F (φ.toSpaceTime (p, t)) τ hτ.le hs := by
  set x := φ.toSpaceTime (p, t) with hx
  set v := φ.kernelDensity x with hvdef
  have hmem : ∀ s ∈ φ.times, s < t → s ∈ φ.kernelTimes x.time := fun s hs hst =>
    chart_mem_kernelTimes φ t.2 hs hst
  have hm : 0 < φ.dim := hdim ▸ hn
  have hdimR : (φ.dim : ℝ) = n := by exact_mod_cast hdim
  have hemb : ∀ s (hs : s ∈ φ.times), MeasurableEmbedding (φ.slice ⟨s, hs⟩) := fun s hs =>
    φ.measurableEmbedding_slice_of_leftAccumulation ⟨s, hs⟩
      (isLeftAccumulationTime_of_leftOpen hI hIl (φ.times_subset hs))
  have hdens : ∀ s (hs : s ∈ φ.times) (hst : s < t),
      Measure.comap (φ.slice ⟨s, hs⟩) (F.kernel ⟨s, φ.times_subset hs⟩ x.time hst.le x.point) =
        densityMeasure φ.metric v s := fun s hs hst =>
    φ.comap_kernel_eq_withDensity_kernelDensity x (hmem s hs hst)
  have hv' : ∀ c ∈ φ.times, ∀ d, c ≤ d → d < t → IsConjugateHeatOn φ.metric c d v := by
    intro c hc d hcd hdt
    have hd : d ∈ φ.times := φ.ordConnected_times.out hc t.2 ⟨hcd, hdt.le⟩
    exact φ.isConjugateHeatOn_kernelDensity x (hmem c hc (hcd.trans_lt hdt)) (hmem d hd hdt) hcd
  have hv0 : ∀ s ∈ φ.times, s < t → ∀ y, 0 ≤ v s y := fun s hs hst y =>
    φ.kernelDensity_nonneg x (hmem s hs hst) y
  have hmass : ∀ s ∈ φ.times, s < t → densityMeasure φ.metric v s univ ≤ 1 := by
    intro s hs hst
    rw [← hdens s hs hst, (hemb s hs).comap_apply]
    have := (F.markov ⟨s, φ.times_subset hs⟩ x.time hst.le).isProbabilityMeasure x.point
    exact prob_le_one
  obtain ⟨τa, hτa, hA⟩ := hK φ.dim hm φ.metric φ.times φ.ordConnected_times φ.isRicciFlowOn t
    htn p v hv' hv0 hmass hconc R ε hε
  obtain ⟨τb, hτb, hB⟩ := hK φ.dim hm φ.metric φ.times φ.ordConnected_times φ.isRicciFlowOn t
    htn p v hv' hv0 hmass hconc R₀ ε hε
  obtain ⟨c, d, hc, hd, hct, htd⟩ := φ.exists_mem_times_lt_lt htn
  obtain ⟨W, -, -, U₀, hU₀, Kc, hKc, r, hr, τw, hτw, hball⟩ :=
    exists_riemannianBallOf_subset_of_mem (hct.trans htd).le
      (φ.metricFamilySmoothOn_of_mem hc hd c d (hct.trans htd).le le_rfl le_rfl) hct htd p
      (univ_mem : (univ : Set φ.Carrier) ∈ 𝓝 p)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1 htn
  set k : ℝ := |R| + |R₀| + 1 with hk
  have hk0 : 0 < k := by positivity
  set τ₁ : ℝ := min (min τa τb) (min (min τw δ) ((r / k) ^ 2)) with hτ₁def
  have hτ₁ : 0 < τ₁ := lt_min (lt_min hτa hτb) (lt_min (lt_min hτw hδ) (by positivity))
  refine ⟨τ₁, hτ₁, fun τ hτ hττ₁ hs => ?_⟩
  have hτa' : τ < τa := hττ₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτb' : τ < τb := hττ₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτw' : τ < τw :=
    hττ₁.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτδ : τ < δ :=
    hττ₁.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hτk : τ < (r / k) ^ 2 := hττ₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set s : ℝ := (t : ℝ) - τ with hsdef
  have hsball : s ∈ Metric.ball (t : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hsJ : s ∈ φ.times := hδJ hsball
  have hst : s < t := by linarith
  have hso : s ∈ φ.openTimes :=
    ⟨hsJ, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Metric.isOpen_ball.mem_nhds hsball) hδJ)⟩
  have hacc := isLeftAccumulationTime_of_leftOpen hI hIl hs
  set e : φ.Carrier → F.Slice ⟨_, hs⟩ := φ.slice ⟨s, hsJ⟩ with hedef
  have he : MeasurableEmbedding e := hemb s hsJ
  have hchart : φ.ChartBallsAgreeAt p ⟨s, hs⟩ r :=
    φ.chartBallsAgreeAt_of_regularBallsAgreeAt hso hacc
      (regularBallsAgree_iff_forall_regularBallsAgreeAt.1 hagree _) p r
  have hballK : riemannianBallOf (φ.metric s) p r ⊆ Kc := fun q hq =>
    (hball s ⟨by linarith, by linarith⟩ p (mem_of_mem_nhds hU₀) hq).2
  have hballeq : ∀ ρ, ρ ≤ r → Metric.ball (e p) ρ =
      e '' riemannianBallOf (φ.metric s) p ρ := fun ρ hρ =>
    (hchart.image_riemannianBallOf hsJ hρ hKc
      ((riemannianBallOf_mono _ _ hρ).trans hballK)).symm
  have hdist : ∀ q ∈ riemannianBallOf (φ.metric s) p r,
      dist (e q) (e p) = (riemannianEDistOf (φ.metric s) p q).toReal := by
    intro q hq
    have hy : edist (e p) (e q) < ENNReal.ofReal r :=
      (φ.edist_slice_le_riemannianEDistOf _ p q).trans_lt hq
    obtain ⟨q', hq', hd⟩ := hchart hsJ r le_rfl ⟨Kc, hKc, hballK⟩ _ hy
    have hqq : q' = q := φ.injective_slice _ hq'
    subst hqq
    rw [dist_comm, dist_edist]
    exact congrArg ENNReal.toReal hd.symm
  have hf : ∀ q, nashPotential F n x τ hs (e q) =
      -Real.log (v s q) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
    intro q
    unfold nashPotential
    rw [show (⟨⟨_, hs⟩, e q⟩ : F.SpaceTime) = φ.toSpaceTime (q, ⟨s, hsJ⟩) from rfl,
      regularPartHeatKernel_toSpaceTime_eq hI hIl φ x hso hst q]
  have hσ : (nashMeasure F x τ hτ.le hs).comap e =
      densityMeasure φ.metric v s := hdens s hsJ hst
  have hsqrt : Real.sqrt τ < r / k := by
    rw [Real.sqrt_lt' (by positivity)]; exact hτk
  have hrad : ∀ R' : ℝ, |R'| ≤ k → R' * Real.sqrt τ ≤ r := fun R' hR' => by
    calc R' * Real.sqrt τ ≤ |R'| * Real.sqrt τ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
      _ ≤ k * (r / k) := mul_le_mul hR' hsqrt.le (Real.sqrt_nonneg _) hk0.le
      _ = r := by field_simp
  have hRr : R * Real.sqrt τ ≤ r := hrad R (by rw [hk]; linarith [abs_nonneg R₀])
  have hR₀r : R₀ * Real.sqrt τ ≤ r := hrad R₀ (by rw [hk]; linarith [abs_nonneg R])
  obtain ⟨hA1, hA2, -⟩ := hA τ hτ hτa'
  obtain ⟨-, -, hB3⟩ := hB τ hτ hτb'
  refine ⟨e p, ?_, ?_, ?_, ?_⟩
  · -- the mass of `B(w, √(8nτ))`
    have h2 := hA2
    rw [hdimR] at h2
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    calc ENNReal.ofReal (1 / 2)
        ≤ densityMeasure φ.metric v s
            (riemannianBallOf (φ.metric s) p (Real.sqrt (8 * n * τ))) := h2
      _ = nashMeasure F x τ hτ.le hs (e ''
            riemannianBallOf (φ.metric s) p (Real.sqrt (8 * n * τ))) := by
          rw [← hσ, he.comap_apply]
      _ ≤ _ := measure_mono (chart_image_ball_subset φ ⟨s, hsJ⟩ p _)
  · -- integrability of `f_x` on `B(w, R√τ)`
    rw [hballeq _ hRr]
    change Integrable _ _
    rw [restrict_image_eq_map_restrict_comap he, he.integrable_map_iff, hσ]
    have hfe : nashPotential F n x τ hs ∘ e =
        fun q => -Real.log (v s q) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := funext hf
    rw [hfe]
    have hfin : densityMeasure φ.metric v s
        (riemannianBallOf (φ.metric s) p (R * Real.sqrt τ)) ≠ ⊤ :=
      (((measure_mono (subset_univ _)).trans (hmass s hsJ hst)).trans_lt
        ENNReal.one_lt_top).ne
    refine Measure.integrableOn_of_bounded (M := ε + R ^ 2 / 4) hfin ?_ ?_
    · have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf φ.Carrier
      exact ((((φ.continuous_kernelDensity x (hmem s hsJ hst)).measurable.log).neg).sub_const
        _).aestronglyMeasurable
    · refine (ae_restrict_iff' (chart_measurableSet_ball φ s p _)).2 (Eventually.of_forall ?_)
      intro q hq
      have hq2 := abs_le.1 (hA1 q hq).2
      rw [hdimR] at hq2
      have hd0 := ENNReal.toReal_nonneg (a := riemannianEDistOf (φ.metric s) p q)
      have hd1 : (riemannianEDistOf (φ.metric s) p q).toReal < R * Real.sqrt τ :=
        ENNReal.toReal_lt_of_lt_ofReal hq
      have hd2 : (riemannianEDistOf (φ.metric s) p q).toReal ^ 2 / (4 * τ) ≤ R ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : (riemannianEDistOf (φ.metric s) p q).toReal ^ 2 ≤ (R * Real.sqrt τ) ^ 2 :=
          pow_le_pow_left₀ hd0 hd1.le 2
        rw [mul_pow, Real.sq_sqrt hτ.le] at h3
        nlinarith
      have hd3 : 0 ≤ (riemannianEDistOf (φ.metric s) p q).toReal ^ 2 / (4 * τ) := by positivity
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hq2.1, hq2.2]
  · -- the pointwise lower bound
    intro y hy
    rw [hballeq _ hRr] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hf q, hdist q (riemannianBallOf_mono _ _ hRr hq)]
    have h3 := abs_le.1 (hA1 q hq).2
    rw [hdimR] at h3
    linarith [h3.1]
  · -- the inner moment
    have hG : gaussTruncMoment φ.dim R₀ = gaussTruncMoment n R₀ := by rw [hdim]
    rw [hballeq _ hR₀r, restrict_image_eq_map_restrict_comap he, he.integral_map, hσ, ← hG]
    refine hB3.trans_eq (setIntegral_congr_fun (chart_measurableSet_ball φ s p _) fun q hq => ?_)
    simp only [hdist q (riemannianBallOf_mono _ _ hR₀r hq)]
    rfl

end Chart

/-! ## The blow-up step for one limit -/

/-- `(-T, 0)` is open. -/
theorem isOpen_limitTimes_blowup (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- **The blow-up step at a regular point of one limit, over the smooth chart child.** The limit
flow is `H_n`-concentrated and almost always intrinsic (Theorem 8.3), so Proposition 9.17(c) and
Lemma 9.19(a) hold; a regular chart at `x` is `n`-dimensional by hypothesis, and its interval is a
neighbourhood of `𝔱(x)` because the limit times `(-T_∞, 0)` are open. -/
theorem limitNashBlowupGaussianAt_of_child {n : ℕ} [NeZero n]
    (hK : ChartKernelGaussianAsymptoticsStatement) : LimitNashBlowupGaussianAtStatement n := by
  intro Y₀ τ₀ Tinf L hdim x hx R₀ R ε hε
  have hIl : ∀ t ∈ L.limit.times, ∃ s ∈ L.limit.times, s < t := by
    rw [L.times_eq]
    exact limitTimes_leftOpen Tinf
  have hai : L.flow.IsAlmostAlwaysIntrinsic :=
    (L.toSetting (empty_subset _)).isAlmostAlwaysIntrinsic none
  have hagree : L.flow.RegularBallsAgree :=
    regularBallsAgree_of_isHConcentrated L.hConcentrated hai L.ordConnected hIl
  obtain ⟨φ, hφ, ⟨p, t⟩, rfl⟩ := hx
  have hIo : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact isOpen_limitTimes_blowup Tinf
  have hopen : L.limit.times ∈ 𝓝 ((φ.toSpaceTime (p, t)).time : ℝ) :=
    hIo.mem_nhds (φ.toSpaceTime (p, t)).time.2
  rw [nhdsWithin_eq_nhds.2 hopen] at hφ
  exact chart_blowup_transfer hK L.ordConnected hIl hagree φ (hdim φ (p, t))
    (Nat.pos_of_ne_zero (NeZero.ne n)) p t hφ
    (chart_kernel_concentration L.ordConnected hIl L.hConcentrated hai φ p t hφ) R₀ R ε hε

end RicciFlow.Bamler.Structure
