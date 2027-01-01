/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashBlowupGaussianAt
import RicciFlow.Analysis.Heat.GaussianSecondMomentExamples

/-! # Small-time Gaussian asymptotics at the base point, over two smooth children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325. `chartKernelGaussianAsymptotics_of_children` proves the frozen
`ChartKernelGaussianAsymptoticsStatement` (`LimitNashBlowupGaussianAt.lean`) over two children
that separate the analysis from the geometry:

* `ChartKernelPointwiseGaussianStatement` (analysis): conclusion 1 of the frozen statement, the
  locally uniform pointwise Gaussian asymptotics `-log v_s ≈ (m/2) log(4πτ) + d²/(4τ)` on
  `B_{g_s}(p, R√τ)`. This is the parabolic blow-up with the Widder-type identification of the
  limit; it uses every hypothesis on `v`.
* `SmallBallGaussianVolumeStatement` (geometry): for a continuous profile `F`,
  `τ^{-m/2} ∫_{B_{g_{t-τ}}(p, R√τ)} F(d_{g_{t-τ}}(p, ·)/√τ) dg_{t-τ} → ∫_{B(0,R)} F(|y|) dy`.
  It mentions no solution: small rescaled balls of a smooth family of metrics are almost
  Euclidean.

Conclusions 2 and 3 are proved here from these. On the ball, conclusion 1 gives
`v_s ≥ e^{-ε'} τ^{-m/2} G(d/√τ)` with `G(r) = (4π)^{-m/2} e^{-r²/4}`, so the mass and the
truncated second moment are bounded below by `e^{-ε'}` times the rescaled integrals of the
second child, whose limits are the Gaussian ball mass, at least `3/4` on `B(0, √(8m))` by
Chebyshev, and `gaussTruncMoment m R`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The children -/

/-- **Child (analysis): pointwise small-time Gaussian asymptotics at the base point.**
Bamler III, proof of `Thm_NN_in_limit` (c), l.5317–5325, in one smooth chart. Under the
hypotheses of `ChartKernelGaussianAsymptoticsStatement` (an `m`-dimensional smooth Ricci flow on
a neighbourhood `J` of `t`, a nonnegative classical conjugate heat solution `v` before `t` of
mass at most `1` concentrating at `p` at the parabolic rate), for all `R` and `ε > 0` and small
`τ > 0`, on `B_{g_{t-τ}}(p, R√τ)`: `v_{t-τ} > 0` and
`|-log v_{t-τ} - (m/2) log(4πτ) - d_{g_{t-τ}}(p, ·)²/(4τ)| ≤ ε`.

*Why true.* Parabolic rescaling by `τ^{-1/2}` around `(p, t)` in a chart orthonormal for
`g_t`: the rescaled metrics converge locally smoothly to the flat metric and
`d_{g_{t-τ}}(p, ·)/√τ → |·|` locally uniformly (smoothness of `g` near `t`). The local mean
value inequality with mass `≤ 1` and interior estimates give local smooth subconvergence of
`τ^{m/2} v` to a nonnegative backward heat solution on `ℝ^m × (-∞, 0)` with mass `≤ 1`;
concentration passes to the limit and forces mass `1` and initial trace `δ_0`. Widder's
uniqueness (in the repository: `eq_heatKernel_of_probability_trace`) identifies the limit with
the Gaussian, so the whole family converges, and a positive limit gives the uniform logarithmic
bound. Everything is local near `p`, so completeness of `M` is not needed. Non-vacuous: flat
`ℝ^m` with the Gaussian backward heat kernel. -/
def ChartKernelPointwiseGaussianStatement : Prop :=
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
      ∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ), 0 < v (t - τ) q ∧
        |-Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) -
          (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ)| ≤ ε

/-- **Child (geometry): rescaled integrals over small balls are Euclidean in the limit.**
For an `m`-dimensional smooth Ricci flow `g` on a neighbourhood `J` of `t` (only the smoothness
of `g` near `t` matters), `p ∈ M`, a continuous `F : ℝ → ℝ` and `R ∈ ℝ`,
`τ^{-m/2} ∫_{B_{g_{t-τ}}(p, R√τ)} F(d_{g_{t-τ}}(p, q)/√τ) dg_{t-τ}(q) → ∫_{B(0, R)} F(|y|) dy`
as `τ ↓ 0`. This is the geometric half of the blow-up in Bamler III, proof of
`Thm_NN_in_limit` (c), l.5317–5325.

*Why true.* In a chart `x` at `p` orthonormal for `g_t`, put `y = x/√τ`. The rescaled metrics
`τ^{-1} g_{t-τ}` read in `y` converge to the Euclidean metric uniformly on compact sets, with
`d_{g_{t-τ}}(p, ·)/√τ → |y|` uniformly on `|y| ≤ R + 1`, and the rescaled volume density
`τ^{-m/2} √det g_{t-τ}` tends to `1` there (the Riemannian volume is `√det G` times the
normalised Haar measure of the chart). The rescaled ball lies between `B(0, R ± δ)` for small
`τ`, `F` is bounded on `[0, R + 1]`, and the spheres are Lebesgue-null. For `R ≤ 0` both
sides are `0`. Non-vacuous: flat `ℝ^m`, where the left side is constant in `τ` and equal to the
right side by scaling. -/
def SmallBallGaussianVolumeStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (F : ℝ → ℝ), Continuous F → ∀ R : ℝ,
    Tendsto (fun τ : ℝ => (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          F ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)))
      (𝓝[>] 0) (𝓝 (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, F ‖y‖))

/-! ## The Gaussian profile -/

/-- The radial profile `G(r) = (4π)^{-m/2} e^{-r²/4}` of the heat measure `N(0, 2 I_m)`. -/
def gaussProfile (m : ℕ) (r : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(r ^ 2 / 4))

theorem gaussProfile_nonneg (m : ℕ) (r : ℝ) : 0 ≤ gaussProfile m r := by
  unfold gaussProfile; positivity

theorem continuous_gaussProfile (m : ℕ) : Continuous (gaussProfile m) := by
  unfold gaussProfile; fun_prop

/-- The Gaussian backward heat kernel at time `-1` is the radial profile. -/
theorem gaussianBackwardHeatKernel_neg_one (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    RicciFlow.Analysis.Heat.gaussianBackwardHeatKernel (-1) y = gaussProfile m ‖y‖ := by
  unfold RicciFlow.Analysis.Heat.gaussianBackwardHeatKernel gaussProfile
  rw [finrank_euclideanSpace_fin]
  congr 1
  · norm_num
  · congr 1; ring

/-- The heat measure `N(0, 2 I_m)` has Lebesgue density `G(|y|)`. -/
theorem gaussianHeatMeasure_one_eq (m : ℕ) :
    gaussianHeatMeasure 1 (0 : EuclideanSpace ℝ (Fin m)) =
      volume.withDensity fun y => ENNReal.ofReal (gaussProfile m ‖y‖) := by
  have h := RicciFlow.Analysis.Heat.withDensity_gaussianBackwardHeatKernel
    (E := EuclideanSpace ℝ (Fin m)) (t := -1) (by norm_num)
  simp only [gaussianBackwardHeatKernel_neg_one, neg_neg, Real.toNNReal_one] at h
  exact h.symm

/-- Integrals over a measurable set against `N(0, 2 I_m)` are Lebesgue integrals against
`G(|y|)`. -/
theorem setIntegral_gaussianHeatMeasure_one (m : ℕ) {s : Set (EuclideanSpace ℝ (Fin m))}
    (hs : MeasurableSet s) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ y in s, f y ∂gaussianHeatMeasure 1 0 = ∫ y in s, f y * gaussProfile m ‖y‖ := by
  have hmeas : Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      ENNReal.ofReal (gaussProfile m ‖y‖) :=
    ((continuous_gaussProfile m).comp continuous_norm).measurable.ennreal_ofReal
  rw [gaussianHeatMeasure_one_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hs]
  refine setIntegral_congr_fun hs fun y _ => ?_
  rw [ENNReal.toReal_ofReal (gaussProfile_nonneg _ _), smul_eq_mul, mul_comm]

/-- The truncated moment is the Lebesgue integral of `(|y|²/4) G(|y|)` over the ball. -/
theorem gaussTruncMoment_eq (m : ℕ) (R : ℝ) :
    gaussTruncMoment m R = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R,
      (fun r => r ^ 2 / 4 * gaussProfile m r) ‖y‖ := by
  unfold gaussTruncMoment
  exact setIntegral_gaussianHeatMeasure_one m measurableSet_ball _

theorem gaussTruncMoment_nonneg (m : ℕ) (R : ℝ) : 0 ≤ gaussTruncMoment m R := by
  unfold gaussTruncMoment
  exact integral_nonneg fun y => by positivity

/-- Chebyshev: `N(0, 2 I_m)` gives mass at least `3/4` to `B(0, √(8m))`, `m > 0`. -/
theorem three_quarters_le_gaussianHeatMeasure_ball (m : ℕ) (hm : 0 < m) :
    (3 / 4 : ℝ) ≤ (gaussianHeatMeasure 1 (0 : EuclideanSpace ℝ (Fin m))).real
      (Metric.ball 0 (Real.sqrt (8 * m))) := by
  set Γ := gaussianHeatMeasure 1 (0 : EuclideanSpace ℝ (Fin m))
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := Γ)
    (ae_of_all _ fun y : EuclideanSpace ℝ (Fin m) => by positivity)
    (integrable_norm_sq_div_four_gaussianHeatMeasure m) (2 * m)
  rw [integral_norm_sq_div_four_gaussianHeatMeasure] at hcheb
  have hsub : (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (8 * m)))ᶜ ⊆
      {y | 2 * (m : ℝ) ≤ ‖y‖ ^ 2 / 4} := by
    intro y hy
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
    have h8 : 8 * (m : ℝ) ≤ ‖y‖ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
      rwa [Real.sq_sqrt (by positivity)] at this
    simp only [mem_ofPred_eq]
    linarith
  have hcompl : Γ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (8 * m)))ᶜ ≤
      1 / 4 := by
    have h1 := measureReal_mono (μ := Γ) hsub
    have h2 : 2 * (m : ℝ) * Γ.real {y | 2 * (m : ℝ) ≤ ‖y‖ ^ 2 / 4} ≤ (m : ℝ) / 2 := hcheb
    have h3 : Γ.real {y | 2 * (m : ℝ) ≤ ‖y‖ ^ 2 / 4} ≤ 1 / 4 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  have hsum := measureReal_add_measureReal_compl (μ := Γ)
    (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin m))) (ε := Real.sqrt (8 * m)))
  rw [probReal_univ] at hsum
  linarith

/-- The limit of the second child for `G` on `B(0, √(8m))` is at least `3/4`. -/
theorem three_quarters_le_integral_gaussProfile_ball (m : ℕ) (hm : 0 < m) :
    (3 / 4 : ℝ) ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (8 * m)),
      gaussProfile m ‖y‖ := by
  have h := setIntegral_gaussianHeatMeasure_one m
    (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin m))) (ε := Real.sqrt (8 * m)))
    (fun _ => (1 : ℝ))
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact three_quarters_le_gaussianHeatMeasure_ball m hm

/-! ## Pointwise and integral lower bounds -/

/-- The logarithmic bound of the first child gives `v ≥ e^{-ε} τ^{-m/2} G(d/√τ)`. -/
theorem le_of_abs_log_le {m : ℕ} {τ w d ε : ℝ} (hτ : 0 < τ) (hw : 0 < w)
    (h : |-Real.log w - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) - d ^ 2 / (4 * τ)| ≤ ε) :
    Real.exp (-ε) * (τ ^ ((m : ℝ) / 2))⁻¹ * gaussProfile m (d / Real.sqrt τ) ≤ w := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have hid : Real.exp (-ε) * (τ ^ ((m : ℝ) / 2))⁻¹ * gaussProfile m (d / Real.sqrt τ) =
      Real.exp (-(m : ℝ) / 2 * Real.log (4 * Real.pi * τ) - d ^ 2 / (4 * τ) - ε) := by
    unfold gaussProfile
    rw [Real.rpow_def_of_pos hτ, Real.rpow_def_of_pos h4, Real.log_mul h4.ne' hτ.ne',
      div_pow, Real.sq_sqrt hτ.le, ← Real.exp_neg (Real.log τ * _)]
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [hid, ← Real.exp_log hw]
  refine Real.exp_le_exp.mpr ?_
  have := (abs_le.mp h).2
  linarith

/-- A lower bound for a weighted integral against `w dμ` on a measurable set, from a pointwise
lower bound `ℓ ≤ h w` there, for a nonnegative weight `h` bounded on the set. -/
theorem setIntegral_le_setIntegral_withDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) {w h ℓ : X → ℝ} (hw : Measurable w)
    (hh : Measurable h) (hℓ : Measurable ℓ) (hh0 : ∀ x, 0 ≤ h x) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    {K : ℝ} (hK : ∀ x ∈ s, h x ≤ K)
    (hfin : μ.withDensity (fun x => ENNReal.ofReal (w x)) s ≠ ⊤)
    (hle : ∀ x ∈ s, ℓ x ≤ h x * w x) :
    ∫ x in s, ℓ x ∂μ ≤ ∫ x in s, h x ∂μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
  set ν := μ.withDensity (fun x => ENNReal.ofReal (w x))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hℓ0) hℓ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hh.aestronglyMeasurable]
  have hmid : ∫⁻ x in s, ENNReal.ofReal (h x) ∂ν =
      ∫⁻ x in s, ENNReal.ofReal (h x * w x) ∂μ := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μ (by fun_prop) (by fun_prop) hs]
    refine setLIntegral_congr_fun hs fun x _ => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hh0 x), mul_comm]
  have hfinite : ∫⁻ x in s, ENNReal.ofReal (h x) ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in s, ENNReal.ofReal K ∂ν)
      ?_ (setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hK x hx))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine ENNReal.toReal_mono hfinite ?_
  rw [hmid]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hle x hx)

/-! ## The assembly -/

/-- **Small-time Gaussian asymptotics at the base point over the two children.** -/
theorem chartKernelGaussianAsymptotics_of_children (hA : ChartKernelPointwiseGaussianStatement)
    (hB : SmallBallGaussianVolumeStatement) : ChartKernelGaussianAsymptoticsStatement := by
  intro m hm M _ _ _ _ _ g J hJ hRF t ht p v hv hv0 hmass hconc R ε hε
  have := borelSpace_borelOf M
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set L₃ := gaussTruncMoment m R with hL₃
  have hL₃0 : 0 ≤ L₃ := gaussTruncMoment_nonneg m R
  set ε₁ := ε / (2 * (L₃ + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁L : ε₁ * (L₃ + 1) = ε / 2 := by
    rw [hε₁]; field_simp
  set r₂ := Real.sqrt (8 * m) with hr₂
  obtain ⟨τa, hτa, hAa⟩ := hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc R ε hε
  obtain ⟨τb, hτb, hAb⟩ := hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc r₂ (1 / 4)
    (by norm_num)
  obtain ⟨τc, hτc, hAc⟩ := hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc R ε₁ hε₁0
  have hB₂ := hB m hm g J hRF t ht p (gaussProfile m) (continuous_gaussProfile m) r₂
  have hB₃ := hB m hm g J hRF t ht p (fun r => r ^ 2 / 4 * gaussProfile m r)
    (by have := continuous_gaussProfile m; fun_prop) R
  rw [← gaussTruncMoment_eq] at hB₃
  have h34 := three_quarters_le_integral_gaussProfile_ball m hm
  -- the window
  have hJt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t - τ ∈ J := by
    have : Tendsto (fun τ : ℝ => t - τ) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have h := ((continuous_sub_left t).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [sub_zero] using h
    exact this ht
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (0 < τ ∧ τ < τa ∧ τ < τb ∧ τ < τc) ∧ t - τ ∈ J ∧
      2 / 3 < (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (r₂ * Real.sqrt τ),
          gaussProfile m ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) ∧
      L₃ - ε / 2 < (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          (fun r => r ^ 2 / 4 * gaussProfile m r)
            ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) ∧
      (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          (fun r => r ^ 2 / 4 * gaussProfile m r)
            ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) < L₃ + 1 := by
    have hmin : (0 : ℝ) < min τa (min τb τc) := lt_min hτa (lt_min hτb hτc)
    filter_upwards [Ioo_mem_nhdsGT hmin, hJt,
      hB₂ (Ioi_mem_nhds (by linarith : (2 / 3 : ℝ) < _)),
      hB₃ (Ioi_mem_nhds (by linarith : L₃ - ε / 2 < L₃)),
      hB₃ (Iio_mem_nhds (by linarith : L₃ < L₃ + 1))] with τ hτ hτJ h2 h3 h3'
    refine ⟨⟨hτ.1, ?_, ?_, ?_⟩, hτJ, h2, h3, h3'⟩
    · exact hτ.2.trans_le (min_le_left _ _)
    · exact hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨τ₁, hτ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨τ₁, hτ₁, fun τ hτ0 hτ1 => ?_⟩
  obtain ⟨⟨hτ, hτa', hτb', hτc'⟩, hsJ, hI₂, hI₃, hI₃'⟩ := hsub ⟨hτ0, hτ1⟩
  set s := t - τ with hs
  have hst : s < t := by rw [hs]; linarith
  have hvs : IsConjugateHeatOn g s s v := hv s hsJ s le_rfl hst
  have hvm : Measurable (v s) :=
    (hvs.sliceSmooth s ⟨le_rfl, le_rfl⟩).continuous.measurable
  have hdm : Measurable fun q => (riemannianEDistOf (g s) p q).toReal :=
    (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g s) p).measurable
      |>.ennreal_toReal
  have hball (r : ℝ) : MeasurableSet (riemannianBallOf (g s) p r) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g s) p)
      continuous_const).measurableSet
  have hfin (r : ℝ) : densityMeasure g v s (riemannianBallOf (g s) p r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans
      (hmass s hsJ hst))
  refine ⟨hAa τ hτ hτa', ?_, ?_⟩
  · -- conclusion 2
    have hr : Real.sqrt (8 * m * τ) = r₂ * Real.sqrt τ := by
      rw [hr₂, Real.sqrt_mul (by positivity)]
    rw [hr]
    have hlow := setIntegral_le_setIntegral_withDensity
      (riemannianVolumeMeasure (𝓡 m) M (g s)) (hball (r₂ * Real.sqrt τ)) hvm
      (h := fun _ => (1 : ℝ))
      (ℓ := fun q => Real.exp (-(1 / 4)) * (τ ^ ((m : ℝ) / 2))⁻¹ *
        gaussProfile m ((riemannianEDistOf (g s) p q).toReal / Real.sqrt τ))
      measurable_const (by
        have := continuous_gaussProfile m
        exact (this.measurable.comp (hdm.div_const _)).const_mul _)
      (fun _ => zero_le_one) (fun _ => mul_nonneg (by positivity) (gaussProfile_nonneg _ _))
      (K := 1) (fun _ _ => le_rfl) (hfin _) (fun q hq => by
        obtain ⟨hpos, hlog⟩ := hAb τ hτ hτb' q hq
        rw [one_mul]
        exact le_of_abs_log_le hτ hpos hlog)
    rw [integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at hlow
    change _ ≤ (densityMeasure g v s).real _ at hlow
    apply ENNReal.ofReal_le_of_le_toReal
    rw [← measureReal_def]
    have he : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ); linarith
    have hI0 : 0 ≤ (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (r₂ * Real.sqrt τ),
          gaussProfile m ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) := by linarith
    nlinarith
  · -- conclusion 3
    have hlow := setIntegral_le_setIntegral_withDensity
      (riemannianVolumeMeasure (𝓡 m) M (g s)) (hball (R * Real.sqrt τ)) hvm
      (h := fun q => (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ))
      (ℓ := fun q => Real.exp (-ε₁) * (τ ^ ((m : ℝ) / 2))⁻¹ *
        (fun r => r ^ 2 / 4 * gaussProfile m r)
          ((riemannianEDistOf (g s) p q).toReal / Real.sqrt τ))
      ((hdm.pow_const 2).div_const _) (by
        have := continuous_gaussProfile m
        exact ((((hdm.div_const _).pow_const 2).div_const 4).mul
          (this.measurable.comp (hdm.div_const _))).const_mul _)
      (fun _ => div_nonneg (sq_nonneg _) (by linarith))
      (fun _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (gaussProfile_nonneg _ _)))
      (K := R ^ 2 / 4) (fun q hq => by
        have hd := ENNReal.toReal_lt_of_lt_ofReal hq
        have hd0 := (riemannianEDistOf (g s) p q).toReal_nonneg
        have hsq : (riemannianEDistOf (g s) p q).toReal ^ 2 ≤ R ^ 2 * τ := by
          have := pow_le_pow_left₀ hd0 hd.le 2
          rwa [mul_pow, Real.sq_sqrt hτ.le] at this
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith)
      (hfin _) (fun q hq => by
        obtain ⟨hpos, hlog⟩ := hAc τ hτ hτc' q hq
        have hl := le_of_abs_log_le hτ hpos hlog
        have hX : ((riemannianEDistOf (g s) p q).toReal / Real.sqrt τ) ^ 2 / 4 =
            (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ) := by
          rw [div_pow, Real.sq_sqrt hτ.le]; ring
        simp only
        rw [hX]
        have hX0 : 0 ≤ (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ) :=
          div_nonneg (sq_nonneg _) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hl hX0])
    rw [integral_const_mul] at hlow
    change _ ≤ ∫ q in _, _ ∂densityMeasure g v s at hlow
    set I₃ := (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          (fun r => r ^ 2 / 4 * gaussProfile m r)
            ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) with hI₃def
    have hI0 : 0 ≤ I₃ := by
      exact mul_nonneg (by positivity)
        (integral_nonneg fun _ => mul_nonneg (by positivity) (gaussProfile_nonneg _ _))
    have he : 1 - ε₁ ≤ Real.exp (-ε₁) := by
      have := Real.add_one_le_exp (-ε₁); linarith
    have hlow' : Real.exp (-ε₁) * I₃ ≤ ∫ q in riemannianBallOf (g s) p (R * Real.sqrt τ),
        (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ) ∂densityMeasure g v s := by
      rw [hI₃def, ← mul_assoc]; exact hlow
    have h1 : (1 - ε₁) * I₃ ≤ Real.exp (-ε₁) * I₃ := mul_le_mul_of_nonneg_right he hI0
    have h2 : ε₁ * I₃ ≤ ε₁ * (L₃ + 1) := mul_le_mul_of_nonneg_left hI₃'.le hε₁0.le
    nlinarith

end RicciFlow.Bamler.Structure
