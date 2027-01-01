/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull
import RicciFlow.Probability.GaussianHeatKernel

/-! # The centre-ball Gaussian integral for one limit, over one blow-up child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5313–5325. `limitNashCenterBallGaussianAt_of_child` proves
`LimitNashCenterBallGaussianAtStatement n` (`NoncollapsedRFLimitPerLimitNull.lean`) over one
posited child, `LimitNashBlowupGaussianAtStatement n`, the blow-up step at a regular point.

* `gaussTruncMoment n R = ∫_{B(0,R)} |y|²/4 dΓ` for the heat measure `Γ = N(0, 2 I_n)`
  (`gaussianHeatMeasure 1 0`), the Gaussian of the blow-up limit at `|t| = 1`;
  `exists_gaussTruncMoment_ge`: it tends to `∫ |y|²/4 dΓ = n/2` (proved).
* The child gives, at small scales `τ`, a point `w` (the worldline point `x(𝔱(x) - τ)` in the
  paper) with: a lower mass bound on `B(w, √(8nτ))`, integrability of `f_x` on
  `B(w, R√τ)`, the pointwise bound `f_x ≥ d(·,w)²/(4τ) - ε` there, and the inner moment
  `∫_{B(w,R₀√τ)} d(·,w)²/(4τ) dν ≥ gaussTruncMoment n R₀ - ε`.
* The glue (proved): an `H_n`-centre `z` lies within `(√(4H_n) + √(8n))√τ` of `w`
  (Chebyshev at `z` and the mass at `w`), so `B(w, R₀√τ) ⊆ B(z, √(Λτ)) ⊆ B(w, R√τ)` for
  `Λ ≥ (R₀ + c)²` and `R = √Λ + c`; then `f_x ≥ 1_{B(w,R₀√τ)} d²/(4τ) - ε` on the centre ball.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The truncated Gaussian second moment -/

/-- **The truncated second moment of the blow-up Gaussian**: `∫_{B(0,R)} |y|²/4 dΓ` for the heat
measure `Γ = N(0, 2 I_n)` on `ℝⁿ`, whose density is `(4π)^{-n/2} e^{-|y|²/4}` (the backward
Gaussian at `|t| = 1`, Bamler III l.5325). -/
def gaussTruncMoment (n : ℕ) (R : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖y‖ ^ 2 / 4 ∂gaussianHeatMeasure 1 0

/-- `|y|²/4` is integrable for the heat measure `N(0, 2 I_n)`. -/
theorem integrable_norm_sq_div_four_gaussianHeatMeasure (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 / 4) (gaussianHeatMeasure 1 0) := by
  rw [gaussianHeatMeasure, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (integrable_norm_add_smul_sq_stdGaussian (0 : EuclideanSpace ℝ (Fin n))
    (Real.sqrt (2 * ((1 : ℝ≥0) : ℝ)))).div_const 4

/-- `∫ |y|²/4 dΓ = n/2` for `Γ = N(0, 2 I_n)`. -/
theorem integral_norm_sq_div_four_gaussianHeatMeasure (n : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 / 4 ∂gaussianHeatMeasure 1 0 = (n : ℝ) / 2 := by
  rw [integral_gaussianHeatMeasure 1 0 (by fun_prop), integral_div,
    integral_norm_add_smul_sq_stdGaussian, norm_zero, Real.sq_sqrt (by positivity),
    finrank_euclideanSpace_fin]
  push_cast
  ring

/-- **The truncated moment tends to `n/2`.** For every `η > 0` there is `R > 0` with
`gaussTruncMoment n R ≥ n/2 - η`. -/
theorem exists_gaussTruncMoment_ge (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ (n : ℝ) / 2 - η ≤ gaussTruncMoment n R := by
  have hmono : Monotone fun k : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) :=
    fun a b hab => Metric.ball_subset_ball (Nat.cast_le.2 hab)
  have hT := tendsto_setIntegral_of_monotone (μ := gaussianHeatMeasure 1 0)
    (f := fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 / 4)
    (fun _ => Metric.isOpen_ball.measurableSet) hmono
    (integrable_norm_sq_div_four_gaussianHeatMeasure n).integrableOn
  rw [Metric.iUnion_ball_nat, setIntegral_univ,
    integral_norm_sq_div_four_gaussianHeatMeasure] at hT
  obtain ⟨k, hk⟩ := (hT.eventually (eventually_gt_nhds (sub_lt_self _ hη))).exists_forall_of_atTop
  refine ⟨(k + 1 : ℕ), by positivity, (hk (k + 1) (Nat.le_succ k)).le⟩

/-! ## The blow-up child -/

/-- **Child: Gaussian asymptotics of the kernel at a regular point at small scales** (Bamler III,
proof of `Thm_NN_in_limit` (c), the blow-up step l.5317–5325). At a regular point `x` of a limit
whose regular charts are `n`-dimensional, for all radii `R₀, R` and `ε > 0` there is `τ₁ > 0`
such that for every `τ ∈ (0, τ₁)` with `s = 𝔱(x) - τ` a limit time there is a point `w ∈ 𝒳_s`
with
1. `ν_{x;s}(B(w, √(8nτ))) ≥ 1/2`;
2. `f_x` is `ν_{x;s}`-integrable on `B(w, R√τ)`;
3. `f_x(y) ≥ d_s(y, w)²/(4τ) - ε` for `y ∈ B(w, R√τ)`;
4. `∫_{B(w, R₀√τ)} d_s(·, w)²/(4τ) dν_{x;s} ≥ gaussTruncMoment n R₀ - ε`.

*Why true.* Take `w = x(s)`, the point of the chart worldline through `x`. A regular chart
around `x` is `n`-dimensional (`NoncollapsedRFLimitRegularDim L`) and contains a backward
parabolic neighbourhood of `x`; on it `ν_{x;s} = K(x;·) dg_s` with `K` the smooth density of
condition (5). Parabolically rescaling by `τ^{-1/2}` around `x`, the chart flow converges
smoothly to flat `ℝⁿ × ℝ_-`, and `d_s` agrees with the Riemannian distance on small balls
(condition (3)), so `d_s(·, w)/√τ` tends to `|·|` in normal coordinates, uniformly on
rescaled balls of radius `R`. The rescaled densities `τ^{n/2} K` are bounded by the local mean
value inequality (mass `≤ 1`), converge locally smoothly to a positive backward heat solution
with mass `1` (no mass escapes, by `H_n`-concentration) concentrating at the origin, hence to
the Gaussian `(4π|t|)^{-n/2} e^{-|y|²/4|t|}` (l.5323–5325). Uniform convergence on the compact
rescaled balls, and the positive lower bound of the Gaussian there, give 3 (as
`f_x = -log K - (n/2) log(4πτ)`), 2 (`f_x` is bounded and continuous there), and 4 (the
boundary sphere is Gaussian-null). For 1, the Gaussian mass of `B(0, √(8n))` is at least
`1 - 2n/(8n) = 3/4` (Chebyshev). Without the dimension hypothesis the normalisation
`(n/2) log(4πτ)` would not match an `m`-dimensional chart, and 3 fails. -/
def LimitNashBlowupGaussianAtStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    NoncollapsedRFLimitRegularDim L → ∀ (x : L.flow.SpaceTime), x ∈ L.flow.regularPart →
    ∀ R₀ R ε : ℝ, 0 < ε → ∃ τ₁ : ℝ, 0 < τ₁ ∧
      ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ → ∀ hs : (x.time : ℝ) - τ ∈ L.limit.times,
        ∃ w : L.flow.Slice ⟨_, hs⟩,
          1 / 2 ≤ (nashMeasure L.flow x τ hτ.le hs).real
            (Metric.ball w (Real.sqrt (8 * n * τ))) ∧
          IntegrableOn (nashPotential L.flow n x τ hs) (Metric.ball w (R * Real.sqrt τ))
            (nashMeasure L.flow x τ hτ.le hs) ∧
          (∀ y ∈ Metric.ball w (R * Real.sqrt τ),
            dist y w ^ 2 / (4 * τ) - ε ≤ nashPotential L.flow n x τ hs y) ∧
          gaussTruncMoment n R₀ - ε ≤ ∫ y in Metric.ball w (R₀ * Real.sqrt τ),
            dist y w ^ 2 / (4 * τ) ∂nashMeasure L.flow x τ hτ.le hs

/-! ## The glue -/

/-- **The centre-ball Gaussian integral for one limit, over the blow-up child.** -/
theorem limitNashCenterBallGaussianAt_of_child {n : ℕ} [NeZero n]
    (hK : LimitNashBlowupGaussianAtStatement n) : LimitNashCenterBallGaussianAtStatement n := by
  intro Y₀ τ₀ Tinf L hdim x hx η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨R₀, hR₀, hG⟩ := exists_gaussTruncMoment_ge n hη3
  have hH : 0 < bamlerHn n := by
    change (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * Real.pi ^ 2 / 2 + 4
    positivity
  have hHr : (0 : ℝ) < bamlerHn n := hH
  set c : ℝ := Real.sqrt (4 * (bamlerHn n : ℝ)) + Real.sqrt (8 * n) with hcdef
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(R₀ + c) ^ 2, fun Λ hΛ => ?_⟩
  have hΛ' : R₀ + c ≤ Real.sqrt Λ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ R₀ + c)]
    exact Real.sqrt_le_sqrt hΛ
  obtain ⟨τ₁, hτ₁, hK'⟩ := hK L hdim x hx R₀ (Real.sqrt Λ + c) (η / 3) hη3
  refine ⟨τ₁, hτ₁, fun τ hτ hτ1 hs z hz => ?_⟩
  obtain ⟨w, hmass, hint, hlow, hmom⟩ := hK' τ hτ hτ1 hs
  set ν := nashMeasure L.flow x τ hτ.le hs with hν
  set f := nashPotential L.flow n x τ hs with hf
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  -- the centre `z` is close to `w`
  have hzc : ν.real (Metric.ball z (Real.sqrt (4 * (bamlerHn n : ℝ) * τ)))ᶜ ≤ 1 / 4 :=
    nashMeasure_real_compl_ball_le L.flow hH x hτ hs z hz (by norm_num)
      (by rw [div_le_iff₀ (by norm_num)]; linarith)
  have hne : (Metric.ball z (Real.sqrt (4 * (bamlerHn n : ℝ) * τ)) ∩
      Metric.ball w (Real.sqrt (8 * n * τ))).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hcon
    have h1 := measureReal_mono (μ := ν) (subset_compl_iff_disjoint_left.2 hcon)
    linarith
  obtain ⟨y₀, hy₀z, hy₀w⟩ := hne
  have hzw : dist z w < c * Real.sqrt τ := by
    rw [Metric.mem_ball] at hy₀z hy₀w
    rw [Real.sqrt_mul' _ hτ.le] at hy₀z hy₀w
    calc dist z w ≤ dist y₀ z + dist y₀ w := dist_triangle_left _ _ _
      _ < _ := by rw [hcdef, add_mul]; linarith
  -- the inner and outer balls
  have hin : Metric.ball w (R₀ * Real.sqrt τ) ⊆ Metric.ball z (Real.sqrt (Λ * τ)) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    rw [Real.sqrt_mul' _ hτ.le]
    calc dist y z ≤ dist y w + dist z w := dist_triangle_right _ _ _
      _ < R₀ * Real.sqrt τ + c * Real.sqrt τ := by linarith
      _ ≤ Real.sqrt Λ * Real.sqrt τ := by nlinarith
  have hout : Metric.ball z (Real.sqrt (Λ * τ)) ⊆
      Metric.ball w ((Real.sqrt Λ + c) * Real.sqrt τ) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    rw [Real.sqrt_mul' _ hτ.le] at hy
    calc dist y w ≤ dist y z + dist z w := dist_triangle _ _ _
      _ < _ := by rw [add_mul]; linarith
  -- the lower comparison function
  set B := Metric.ball z (Real.sqrt (Λ * τ)) with hB
  set A := Metric.ball w (R₀ * Real.sqrt τ) with hA
  set g : L.flow.Slice ⟨_, hs⟩ → ℝ := fun y => dist y w ^ 2 / (4 * τ) with hg
  have hgA : IntegrableOn g A ν := by
    refine Measure.integrableOn_of_bounded (M := R₀ ^ 2 / 4) (measure_ne_top ν _)
      ((((continuous_id.dist continuous_const).pow 2).div_const _).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (Eventually.of_forall ?_)
    intro y hy
    rw [Metric.mem_ball] at hy
    have hd := dist_nonneg (x := y) (y := w)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity)
      (by norm_num)]
    have : dist y w ^ 2 ≤ (R₀ * Real.sqrt τ) ^ 2 := pow_le_pow_left₀ hd hy.le 2
    rw [mul_pow, Real.sq_sqrt hτ.le] at this
    nlinarith
  have hind : IntegrableOn (A.indicator g) B ν :=
    ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hgA).integrableOn
  have hfB : IntegrableOn f B ν := hint.mono_set hout
  have hcmp : ∀ y ∈ B, A.indicator g y - η / 3 ≤ f y := by
    intro y hy
    have h := hlow y (hout hy)
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA]
      exact h
    · rw [indicator_of_notMem hyA]
      have : 0 ≤ g y := by positivity
      linarith
  have hmono := setIntegral_mono_on (hind.sub (integrableOn_const (measure_ne_top ν _))) hfB
    Metric.isOpen_ball.measurableSet hcmp
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hind (integrableOn_const (measure_ne_top ν _)), setIntegral_const,
    setIntegral_indicator Metric.isOpen_ball.measurableSet, inter_eq_right.2 hin,
    smul_eq_mul] at hmono
  have hm1 : ν.real B ≤ 1 := measureReal_le_one
  have hm0 : 0 ≤ ν.real B := measureReal_nonneg
  have : ν.real B * (η / 3) ≤ η / 3 := by nlinarith
  linarith

end RicciFlow.Bamler.Structure
