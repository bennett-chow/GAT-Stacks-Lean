/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local `L²` decay and a uniform Lipschitz bound give pointwise decay

`tendsto_zero_of_lintegral_sq`: on an open set `W` of a finite-dimensional space with a
measure positive on open sets, a sequence `f_i` that is eventually differentiable on every
compact subset of `W`, with first derivatives eventually bounded on compacta, and whose local
`L²` integrals near each point tend to `0`, tends to `0` pointwise on `W`.

Proof: if `‖f_i(x)‖ ≥ ε` and `‖Df_i‖ ≤ L` on a closed ball around `x`, then `‖f_i‖ ≥ ε / 2` on
the ball of radius `min r (ε / (2 (|L| + 1)))` (mean value inequality), so the local `L²`
integral is at least `(ε / 2)² μ(ball) > 0`.

Used with `RicciFlow.Analysis.mapCInfConvergenceOnCompacts_of_bounds` (pointwise limit plus
derivative bounds give `C^∞` convergence) to turn `L²` decay with interior bounds into `C^p`
decay.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace RicciFlow.Analysis

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local `L²` decay plus a Lipschitz bound give pointwise decay.** -/
theorem tendsto_zero_of_lintegral_sq (μ : Measure V) [μ.IsOpenPosMeasure] {W : Set V}
    (hW : IsOpen W) {f : ℕ → V → F}
    (hsm : ∀ Q ⊆ W, IsCompact Q → ∀ᶠ i in atTop, ∀ q ∈ Q, DifferentiableAt ℝ (f i) q)
    (hb : ∀ Q ⊆ W, IsCompact Q → ∃ L : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q, ‖fderiv ℝ (f i) q‖ ≤ L)
    (hL2 : ∀ x ∈ W, ∃ S ∈ 𝓝 x,
      Tendsto (fun i => ∫⁻ q in S, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ) atTop (𝓝 0)) :
    ∀ x ∈ W, Tendsto (fun i => f i x) atTop (𝓝 0) := by
  intro x hx
  obtain ⟨S, hS, hT⟩ := hL2 x hx
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hW.mem_nhds hx) hS)
  set r := r' / 2 with hrdef
  have hr : 0 < r := half_pos hr'
  have hcb : closedBall x r ⊆ W ∩ S :=
    (closedBall_subset_ball (half_lt_self hr')).trans hball
  have hQ : IsCompact (closedBall x r) := isCompact_closedBall x r
  obtain ⟨L, hL⟩ := hb _ (hcb.trans inter_subset_left) hQ
  have hdiff := hsm _ (hcb.trans inter_subset_left) hQ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set ρ := min r (ε / (2 * (|L| + 1))) with hρdef
  have hL1 : 0 < |L| + 1 := by positivity
  have hρ : 0 < ρ := lt_min hr (by positivity)
  set c : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) ^ 2) * μ (ball x ρ) with hcdef
  have hc : 0 < c := by
    refine ENNReal.mul_pos ?_ (measure_ball_pos μ x hρ).ne'
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  filter_upwards [hT.eventually (gt_mem_nhds hc), hL, hdiff] with i hi hLi hdi
  rw [dist_zero_right]
  by_contra hcon
  rw [not_lt] at hcon
  have hlow : ∀ y ∈ ball x ρ, ENNReal.ofReal ((ε / 2) ^ 2) ≤ ENNReal.ofReal (‖f i y‖ ^ 2) := by
    intro y hy
    have hyr : y ∈ closedBall x r :=
      ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hy)
    have hmv := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdi z hz) (fun z hz => hLi z hz) (mem_closedBall_self hr.le) hyr
    have hyx : ‖y - x‖ < ε / (2 * (|L| + 1)) := by
      have := mem_ball_iff_norm.1 hy
      exact this.trans_le (min_le_right _ _)
    have hLy : L * ‖y - x‖ ≤ ε / 2 := by
      calc L * ‖y - x‖ ≤ (|L| + 1) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (norm_nonneg _)
        _ ≤ (|L| + 1) * (ε / (2 * (|L| + 1))) :=
            mul_le_mul_of_nonneg_left hyx.le hL1.le
        _ = ε / 2 := by field_simp
    have hfy : ε / 2 ≤ ‖f i y‖ := by
      have h1 : ‖f i x‖ ≤ ‖f i y‖ + ‖f i y - f i x‖ := by
        have := norm_sub_le (f i y) (f i y - f i x)
        simpa using this
      linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfy 2)
  have hge : c ≤ ∫⁻ q in S, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ := by
    calc c = ∫⁻ _ in ball x ρ, ENNReal.ofReal ((ε / 2) ^ 2) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ q in ball x ρ, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ :=
          lintegral_mono_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet hlow)
      _ ≤ ∫⁻ q in S, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ := by
          refine lintegral_mono_set ?_
          exact (ball_subset_closedBall.trans
            ((closedBall_subset_closedBall (min_le_left _ _)).trans hcb)).trans
            inter_subset_right
  exact absurd hi (not_lt.2 hge)

end RicciFlow.Analysis
