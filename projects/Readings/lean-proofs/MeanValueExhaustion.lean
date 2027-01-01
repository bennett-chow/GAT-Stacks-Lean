/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.MeanValueInequality

/-! # The mean value inequality on an open ball, by exhaustion

Source: Differential Geometry Stacks Project, *Harmonic functions*,
`harmonic-functions/mean-value.html#mean` and its proof `#proof`.

`RicciFlow.Analysis.MeanValueInequality.mean_value_inequality` proves
`u(p)² V_p(R) ≤ Cₙ ∫_{B_R(p)} u²`, with `Cₙ = 4 (112 n (√2)ⁿ)ⁿ` and `V_p(R) = μ(B_R(p))`,
for `u` continuous on the *closed* ball. The page then removes that restriction: a function given
only on the open ball `B_R(p)` is handled by applying the closed-ball case on `B̄_r(p)`, `r < R`,
and letting `r ↑ R`. This file carries out that limiting step.

* The volume `V_p(r)` increases to `V_p(R)` as `r ↑ R` (continuity of `μ` from below, since
  `B_R(p)` is the increasing union of the balls `B_{R - 1/(k+1)}(p)`).
* The integral `∫_{B_r(p)} u²` is at most `∫_{B_R(p)} u²`, because `u² ≥ 0`.
* The left side `u(p)²` does not depend on `r`.

On the open ball `u²` need not be integrable, and Mathlib's Bochner integral of a non-integrable
function is `0`; a real-valued statement would then be false. So the main theorem is stated with the
lower Lebesgue integral `∫⁻ ofReal (u²)` in `[0, ∞]`; when it is infinite the inequality holds
trivially. When `u²` is integrable on `B_R(p)` the real form of the page follows
(`mean_value_inequality_ball_of_integrableOn`).

The slope hypothesis is the one of the closed-ball theorem at radius `R`. Since `B_r(p) ⊆ B_R(p)`,
it implies the slope hypothesis at every smaller radius `r`, which is what the closed-ball theorem
uses.
-/

namespace RicciFlow.Analysis.MeanValueExhaustion

open MeasureTheory Metric

/-- **Mean value inequality on an open ball.** Let `X` be a proper pseudo-metric space with a
measure `μ` finite on compact sets, `n ≥ 1`, with the volume ratio `μ(B_x(r)) / rⁿ`
nonincreasing in `r > 0` at every center (`hratio`, the Bishop–Gromov input). Let `u` be
continuous on the *open* ball `B_R(p)` and satisfy the slope bound `hslope` there: whenever
`B_ρ(y) ⊆ B_R(p)` and `|u| ≤ A` on `B_ρ(y)`, `|u(z) - u(y)| ≤ (14 n A / ρ) d(z, y)` on
`B_{ρ/2}(y)`. Then, in `[0, ∞]`,
`u(p)² · μ(B_R(p)) ≤ 4 (112 n (√2)ⁿ)ⁿ ∫⁻_{B_R(p)} u² dμ`.

Proof. For `0 < r < R`, `u` is continuous on `B̄_r(p) ⊆ B_R(p)` and `hslope` restricts to
`B_r(p)`, so the closed-ball theorem gives the bound with `B_r(p)` on both sides; enlarging the
integral to `B_R(p)` costs nothing since `u² ≥ 0`. Continuity of `μ` from below along
`r_k = R - 1/(k+1)` gives `μ(B_R(p)) = sup_k μ(B_{r_k}(p))`. No `R > 0` is needed: for `R ≤ 0`
the ball is empty. -/
theorem mean_value_inequality_ball
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasureOnCompacts μ] {n : ℕ}
    (hn : 1 ≤ n)
    (hratio : ∀ (x : X) (r s : ℝ), 0 < r → r ≤ s →
      (μ (Metric.ball x s)).toReal / s ^ n ≤ (μ (Metric.ball x r)).toReal / r ^ n)
    {u : X → ℝ} {p : X} {R : ℝ}
    (hu : ContinuousOn u (Metric.ball p R))
    (hslope : ∀ (y : X) (ρ A : ℝ), 0 < ρ → Metric.ball y ρ ⊆ Metric.ball p R →
      (∀ z ∈ Metric.ball y ρ, |u z| ≤ A) →
      ∀ z ∈ Metric.ball y (ρ / 2), |u z - u y| ≤ 14 * n * A / ρ * dist z y) :
    ENNReal.ofReal (u p ^ 2) * μ (Metric.ball p R) ≤
      ENNReal.ofReal (4 * (112 * n * Real.sqrt 2 ^ n) ^ n) *
        ∫⁻ x in Metric.ball p R, ENNReal.ofReal (u x ^ 2) ∂μ := by
  set C : ℝ := 4 * (112 * n * Real.sqrt 2 ^ n) ^ n with hC_def
  have hC : 0 ≤ C := by positivity
  -- the closed-ball theorem on each smaller ball, with the integral enlarged to `B_R(p)`
  have hstep : ∀ r, r < R → ENNReal.ofReal (u p ^ 2) * μ (ball p r) ≤
      ENNReal.ofReal C * ∫⁻ x in ball p R, ENNReal.ofReal (u x ^ 2) ∂μ := by
    intro r hr
    rcases le_or_gt r 0 with h0 | h0
    · rw [ball_eq_empty.2 h0, measure_empty, mul_zero]
      exact bot_le
    have hur : ContinuousOn u (closedBall p r) := hu.mono (closedBall_subset_ball hr)
    have key := RicciFlow.Analysis.MeanValueInequality.mean_value_inequality μ hn hratio h0 hur
      fun y ρ A hρ hy => hslope y ρ A hρ (hy.trans (ball_subset_ball hr.le))
    have hint : IntegrableOn (fun x => u x ^ 2) (ball p r) μ :=
      ((hur.pow 2).integrableOn_compact' (isCompact_closedBall p r)
        measurableSet_closedBall).mono_set ball_subset_closedBall
    calc ENNReal.ofReal (u p ^ 2) * μ (ball p r)
          = ENNReal.ofReal (u p ^ 2 * (μ (ball p r)).toReal) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      _ ≤ ENNReal.ofReal (C * ∫ x in ball p r, u x ^ 2 ∂μ) := ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal C * ∫⁻ x in ball p r, ENNReal.ofReal (u x ^ 2) ∂μ := by
          rw [ENNReal.ofReal_mul hC,
            ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
      _ ≤ ENNReal.ofReal C * ∫⁻ x in ball p R, ENNReal.ofReal (u x ^ 2) ∂μ := by
          gcongr
  -- exhaustion of `B_R(p)` by the balls of radius `R - 1/(k+1)`
  have hunion : ball p R = ⋃ k : ℕ, ball p (R - 1 / ((k : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_iUnion, mem_ball]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun k : ℕ => ball p (R - 1 / ((k : ℝ) + 1)) := by
    intro i j hij
    apply ball_subset_ball
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hV : μ (ball p R) = ⨆ k : ℕ, μ (ball p (R - 1 / ((k : ℝ) + 1))) := by
    rw [← hmono.measure_iUnion, ← hunion]
  rw [hV, ENNReal.mul_iSup]
  refine iSup_le fun k => hstep _ ?_
  have : 0 < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- **Mean value inequality on an open ball, real form.** Under the hypotheses of
`mean_value_inequality_ball`, if moreover `u²` is integrable on `B_R(p)`, then
`u(p)² · V_p(R) ≤ 4 (112 n (√2)ⁿ)ⁿ ∫_{B_R(p)} u² dμ`, the page's
`|u(p)|² ≤ (Cₙ / V_p(R)) ∫ u²` multiplied out. The integrability hypothesis is what makes the
real (Bochner) integral equal to the lower integral of `mean_value_inequality_ball`; without it the
Bochner integral is `0` and the real form can fail. The volume `V_p(R)` is finite because the ball
has compact closure. -/
theorem mean_value_inequality_ball_of_integrableOn
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasureOnCompacts μ] {n : ℕ}
    (hn : 1 ≤ n)
    (hratio : ∀ (x : X) (r s : ℝ), 0 < r → r ≤ s →
      (μ (Metric.ball x s)).toReal / s ^ n ≤ (μ (Metric.ball x r)).toReal / r ^ n)
    {u : X → ℝ} {p : X} {R : ℝ}
    (hu : ContinuousOn u (Metric.ball p R))
    (hslope : ∀ (y : X) (ρ A : ℝ), 0 < ρ → Metric.ball y ρ ⊆ Metric.ball p R →
      (∀ z ∈ Metric.ball y ρ, |u z| ≤ A) →
      ∀ z ∈ Metric.ball y (ρ / 2), |u z - u y| ≤ 14 * n * A / ρ * dist z y)
    (hint : MeasureTheory.IntegrableOn (fun x => u x ^ 2) (Metric.ball p R) μ) :
    u p ^ 2 * (μ (Metric.ball p R)).toReal ≤
      4 * (112 * n * Real.sqrt 2 ^ n) ^ n * ∫ x in Metric.ball p R, u x ^ 2 ∂μ := by
  have h := mean_value_inequality_ball μ hn hratio hu hslope
  have hI0 : 0 ≤ ∫ x in ball p R, u x ^ 2 ∂μ :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := μ) (x := p) (r := R)).ne,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hI0)).1 h

end RicciFlow.Analysis.MeanValueExhaustion
