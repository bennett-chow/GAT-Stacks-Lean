/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # A mean value inequality from a slope bound and volume comparison

Source: Differential Geometry Stacks Project, *Harmonic functions*,
`harmonic-functions/mean-value.html#mean` and its proof `#proof`.

Let `u` be harmonic on the ball `B_R(p)` of a complete manifold `Mⁿ` with `Ric ≥ 0`, and write
`V_p(R)` for the volume of that ball. The page proves
`|u(p)|² ≤ (Cₙ / V_p(R)) ∫_{B_R(p)} u² dV` with `c = (56 n 2^{n/2})⁻¹` and `Cₙ = 4 (2/c)ⁿ`.

Here the argument is carried out in a proper pseudo-metric space `X` with a measure `μ` that is
finite on compact sets. The two geometric inputs of the page are hypotheses.

* *Volume comparison* (Bishop–Gromov for `Ric ≥ 0`): for every center `x` the ratio
  `V_x(r) / rⁿ` is nonincreasing in `r > 0`.
* *Slope bound* (Cheng–Yau, integrated along a minimizing segment): if `B_ρ(y) ⊆ B_R(p)` and
  `|u| ≤ A` on `B_ρ(y)`, then `|u(z) - u(y)| ≤ (14 n A / ρ) d(z, y)` for `z ∈ B_{ρ/2}(y)`.
  On a manifold this follows from the page's bound `|∇u| ≤ 7nA'/ρ'` applied on the balls
  `B_{ρ/2}(w) ⊆ B_ρ(y)`, `w ∈ B_{ρ/2}(y)`, and a minimizing segment from `y` to `z`, which
  stays in `B_{ρ/2}(y)`.

The function `u` is assumed continuous on the closed ball, as in the page's first case ("work
first with `u` defined on a neighborhood of the closed ball"). The passage to a function given
only on the open ball, by exhaustion, is a separate limiting step and is not formalized here.

The conclusion is stated multiplied out, `u(p)² V_p(R) ≤ Cₙ ∫_{B_R(p)} u²`, so it needs no
positivity of `V_p(R)`. With `2^{n/2} = (√2)ⁿ` the constant is `Cₙ = 4 (112 n (√2)ⁿ)ⁿ`.
-/

namespace RicciFlow.Analysis.MeanValueInequality

open MeasureTheory Metric

/-- **Mean value inequality.** Let `X` be a proper pseudo-metric space with a measure `μ` that is
finite on compact sets, `n ≥ 1`, and suppose the volume ratio `μ(B_x(r)) / rⁿ` is nonincreasing in
`r > 0` at every center `x` (`hratio`, the Bishop–Gromov input). Let `u` be continuous on the
closed ball `B̄_R(p)`, `R > 0`, and suppose the slope bound `hslope`: whenever
`B_ρ(y) ⊆ B_R(p)` and `|u| ≤ A` there, `|u(z) - u(y)| ≤ (14 n A / ρ) d(z, y)` on `B_{ρ/2}(y)`.
Then
`u(p)² · μ(B_R(p)) ≤ 4 (112 n (√2)ⁿ)ⁿ ∫_{B_R(p)} u² dμ`,
which is the page's `|u(p)|² ≤ (Cₙ / V_p(R)) ∫ u²` with `c = (56 n 2^{n/2})⁻¹`, `Cₙ = 4 (2/c)ⁿ`.

Proof as on the page. Maximize `δ(y)ⁿ u(y)²`, `δ(y) = R - d(y, p)`, over the compact closed ball
(this uses properness and continuity of `u`); call a maximum point `x`, `a = δ(x)`, `H = |u(x)|`.
Comparing with `y = p` gives `Rⁿ u(p)² ≤ aⁿ H²`. If `a = 0` then `u(p) = 0`. Otherwise maximality
gives `|u| ≤ (√2)ⁿ H` on `B_{a/2}(x)`, and `hslope` with `ρ = a/2` gives `|u| ≥ H/2` on
`B_{ca}(x)`. The inclusion `B_R(p) ⊆ B_{2R}(x)` and `hratio` at the center `x` give
`μ(B_{ca}(x)) ≥ (ca / 2R)ⁿ μ(B_R(p))`, and the factor `aⁿ` cancels against the weight. -/
theorem mean_value_inequality
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasureOnCompacts μ] {n : ℕ}
    (hn : 1 ≤ n)
    (hratio : ∀ (x : X) (r s : ℝ), 0 < r → r ≤ s →
      (μ (Metric.ball x s)).toReal / s ^ n ≤ (μ (Metric.ball x r)).toReal / r ^ n)
    {u : X → ℝ} {p : X} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (Metric.closedBall p R))
    (hslope : ∀ (y : X) (ρ A : ℝ), 0 < ρ → Metric.ball y ρ ⊆ Metric.ball p R →
      (∀ z ∈ Metric.ball y ρ, |u z| ≤ A) →
      ∀ z ∈ Metric.ball y (ρ / 2), |u z - u y| ≤ 14 * n * A / ρ * dist z y) :
    u p ^ 2 * (μ (Metric.ball p R)).toReal ≤
      4 * (112 * n * Real.sqrt 2 ^ n) ^ n * ∫ x in Metric.ball p R, u x ^ 2 ∂μ := by
  set S : ℝ := Real.sqrt 2 ^ n with hS_def
  have hS1 : 1 ≤ S := one_le_pow₀ (Real.one_le_sqrt.2 (by norm_num))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- integrability of `u²` on the ball and nonnegativity of the integral
  have hint : IntegrableOn (fun x => u x ^ 2) (ball p R) μ :=
    ((hu.pow 2).integrableOn_compact' (isCompact_closedBall p R)
      measurableSet_closedBall).mono_set ball_subset_closedBall
  have hI0 : 0 ≤ ∫ x in ball p R, u x ^ 2 ∂μ :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  -- maximize the weight `δ(x)ⁿ u(x)²` with `δ(x) = R - d(p, x)` over the closed ball
  set F : X → ℝ := fun y => (R - dist y p) ^ n * u y ^ 2 with hF_def
  have hFc : ContinuousOn F (closedBall p R) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow n).continuousOn.mul
      (hu.pow 2)
  obtain ⟨x, hxK, hxmax⟩ := (isCompact_closedBall p R).exists_isMaxOn
    ⟨p, mem_closedBall_self hR.le⟩ hFc
  have hmax : ∀ y ∈ closedBall p R, F y ≤ F x := fun y hy => hxmax hy
  set a : ℝ := R - dist x p with ha_def
  set H : ℝ := |u x| with hH_def
  have hH0 : 0 ≤ H := abs_nonneg _
  have ha0 : 0 ≤ a := by rw [mem_closedBall] at hxK; linarith
  have hpmax : R ^ n * u p ^ 2 ≤ a ^ n * H ^ 2 := by
    have := hmax p (mem_closedBall_self hR.le)
    simpa [F, hH_def, ha_def, sq_abs] using this
  rcases ha0.eq_or_lt with ha | ha
  · -- the maximum is zero, so `u p = 0`
    have hup : u p ^ 2 = 0 := by
      rw [← ha, zero_pow (by omega), zero_mul] at hpmax
      have : 0 < R ^ n := pow_pos hR n
      nlinarith [sq_nonneg (u p)]
    rw [hup, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by nlinarith) _)) hI0
  -- a positive maximum: work on balls around the maximum point `x`
  have hsub : ∀ r, r ≤ a → ball x r ⊆ ball p R := by
    intro r hr y hy
    rw [mem_ball] at hy ⊢
    have := dist_triangle y x p
    linarith
  -- step 1: on `B_{a/2}(x)` the room is at least `a/2`, so `|u| ≤ 2^{n/2} H`
  have hbound : ∀ y ∈ ball x (a / 2), |u y| ≤ S * H := by
    intro y hy
    have hyK : y ∈ closedBall p R := ball_subset_closedBall (hsub (a / 2) (by linarith) hy)
    have hδ : a / 2 ≤ R - dist y p := by
      rw [mem_ball] at hy
      have := dist_triangle y x p
      linarith
    have h1 : (a / 2) ^ n * u y ^ 2 ≤ a ^ n * H ^ 2 := by
      have := hmax y hyK
      simp only [F] at this
      calc (a / 2) ^ n * u y ^ 2 ≤ (R - dist y p) ^ n * u y ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hδ n) (sq_nonneg _)
        _ ≤ (R - dist x p) ^ n * u x ^ 2 := this
        _ = a ^ n * H ^ 2 := by rw [hH_def, sq_abs, ha_def]
    have h2 : a ^ n * H ^ 2 = (a / 2) ^ n * (S * H) ^ 2 := by
      rw [hS_def, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num),
        div_pow]
      field_simp
    have h3 : u y ^ 2 ≤ (S * H) ^ 2 := by
      rw [h2] at h1
      exact le_of_mul_le_mul_left h1 (pow_pos (by linarith) n)
    have := (pow_le_pow_iff_left₀ (abs_nonneg (u y)) (mul_nonneg (by linarith : (0 : ℝ) ≤ S) hH0)
      two_ne_zero).1
      (by rwa [sq_abs])
    exact this
  -- step 2: the constant `c = (56 n 2^{n/2})⁻¹`; `|u| ≥ H/2` on `B_{ca}(x)`
  set c : ℝ := (56 * n * S)⁻¹ with hc_def
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hS0 : S ≠ 0 := (by linarith : (0 : ℝ) < S).ne'
  have hpos : 0 < 56 * (n : ℝ) * S := mul_pos (by linarith) (by linarith)
  have hc0 : 0 < c := inv_pos.2 hpos
  have hcK : c * (56 * n * S) = 1 := inv_mul_cancel₀ hpos.ne'
  have hca : c * a ≤ a / 4 := by
    have h56 : 56 ≤ 56 * (n : ℝ) * S := by nlinarith
    have : c ≤ 1 / 4 := by
      nlinarith [mul_nonneg hc0.le (show 0 ≤ 56 * (n : ℝ) * S - 56 by linarith)]
    nlinarith
  have hnear : ∀ z ∈ ball x (c * a), H / 2 ≤ |u z| := by
    intro z hz
    have hz' : z ∈ ball x (a / 2 / 2) := ball_subset_ball (by linarith) hz
    have hsl := hslope x (a / 2) (S * H) (by linarith) (hsub _ (by linarith)) hbound z hz'
    rw [mem_ball] at hz
    have hcoef : 0 ≤ 14 * n * (S * H) / (a / 2) :=
      div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) hH0)) (by linarith)
    have hd : 14 * n * (S * H) / (a / 2) * dist z x ≤ 14 * n * (S * H) / (a / 2) * (c * a) :=
      mul_le_mul_of_nonneg_left hz.le hcoef
    have he : 14 * n * (S * H) / (a / 2) * (c * a) = H / 2 := by
      rw [hc_def]
      field_simp
      ring
    have := abs_sub_abs_le_abs_sub (u x) (u z)
    rw [abs_sub_comm] at this
    linarith
  -- step 3: relative volume comparison, via `B_R(p) ⊆ B_{2R}(x)`
  have hVfin : ∀ y r, μ (ball y r) ≠ ⊤ := fun y r => measure_ball_lt_top.ne
  have hball2 : ball p R ⊆ ball x (2 * R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hxK
    have := dist_triangle y p x
    rw [dist_comm p x] at this
    linarith
  have hca0 : 0 < c * a := mul_pos hc0 ha
  have hca2R : c * a ≤ 2 * R := by
    have : a ≤ R := by rw [ha_def]; linarith [dist_nonneg (x := x) (y := p)]
    linarith
  have hvol : (μ (ball p R)).toReal * (c * a) ^ n ≤
      (μ (ball x (c * a))).toReal * (2 * R) ^ n := by
    have hVmono : (μ (ball p R)).toReal ≤ (μ (ball x (2 * R))).toReal :=
      ENNReal.toReal_mono (hVfin _ _) (measure_mono hball2)
    have h1 : (μ (ball p R)).toReal / (2 * R) ^ n ≤ (μ (ball x (c * a))).toReal / (c * a) ^ n :=
      le_trans (div_le_div_of_nonneg_right hVmono (pow_pos (by linarith) n).le)
        (hratio x (c * a) (2 * R) hca0 hca2R)
    rwa [div_le_div_iff₀ (pow_pos (by linarith) n) (pow_pos hca0 n)] at h1
  -- step 4: the integral over `B_R(p)` dominates `(H/2)² V_x(ca)`
  have hlow : (H / 2) ^ 2 * (μ (ball x (c * a))).toReal ≤ ∫ y in ball p R, u y ^ 2 ∂μ := by
    have hsubca : ball x (c * a) ⊆ ball p R := hsub _ (by linarith)
    calc (H / 2) ^ 2 * (μ (ball x (c * a))).toReal
          = ∫ _ in ball x (c * a), (H / 2) ^ 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ ∫ y in ball x (c * a), u y ^ 2 ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (hVfin _ _)) (hint.mono_set hsubca)
            measurableSet_ball fun y hy => ?_
          have := hnear y hy
          have hH : 0 ≤ H / 2 := by linarith
          rw [← sq_abs (u y)]
          gcongr
      _ ≤ ∫ y in ball p R, u y ^ 2 ∂μ :=
          setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall hsubca)
  -- step 5: assemble; the lost volume cancels the weight at the maximum
  have hK0 : 0 ≤ 112 * (n : ℝ) * S := by nlinarith
  have hKc : (112 * (n : ℝ) * S) ^ n * c ^ n = 2 ^ n := by
    rw [← mul_pow, hc_def]
    congr 1
    field_simp
    ring
  have hV0 : 0 ≤ (μ (ball p R)).toReal := ENNReal.toReal_nonneg
  set V := (μ (ball p R)).toReal
  set W := (μ (ball x (c * a))).toReal
  set I := ∫ y in ball p R, u y ^ 2 ∂μ
  have e1 : (2 * R) ^ n * (u p ^ 2 * V) ≤ (2 * R) ^ n * ((112 * n * S) ^ n * H ^ 2 * W) :=
    calc (2 * R) ^ n * (u p ^ 2 * V) = 2 ^ n * (R ^ n * u p ^ 2) * V := by ring
      _ ≤ 2 ^ n * (a ^ n * H ^ 2) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpmax (by positivity)) hV0
      _ = ((112 * n * S) ^ n * c ^ n) * H ^ 2 * (V * a ^ n) := by rw [hKc]; ring
      _ = (112 * n * S) ^ n * H ^ 2 * (V * (c * a) ^ n) := by ring
      _ ≤ (112 * n * S) ^ n * H ^ 2 * (W * (2 * R) ^ n) :=
          mul_le_mul_of_nonneg_left hvol (mul_nonneg (pow_nonneg hK0 n) (sq_nonneg H))
      _ = (2 * R) ^ n * ((112 * n * S) ^ n * H ^ 2 * W) := by ring
  have e2 := le_of_mul_le_mul_left e1 (pow_pos (by linarith) n)
  calc u p ^ 2 * V ≤ (112 * n * S) ^ n * H ^ 2 * W := e2
    _ = 4 * (112 * n * S) ^ n * ((H / 2) ^ 2 * W) := by ring
    _ ≤ 4 * (112 * n * S) ^ n * I :=
        mul_le_mul_of_nonneg_left hlow (mul_nonneg (by norm_num) (pow_nonneg hK0 n))
end RicciFlow.Analysis.MeanValueInequality
