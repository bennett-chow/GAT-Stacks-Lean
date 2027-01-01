/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-!
# Ball mass about `H`-centres of a metric flow pair

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.23, Claim 9.23.2 (arXiv v2 `synthflow31-arxiv-2.tex`, the step after display (9.8)): for
a time `t*` before `t(x_∞)` close to it and an `H`-centre `x*` of `x_∞` at `t*`, the
`W₁` triangle inequality and the variance bound of the centre give
`μ^∞_{t*}(B(x*, r*/4)) ≥ ½ μ^∞_{t(x_∞)}(B(x_∞, r*/8))`.

This file proves that step for an arbitrary metric flow pair (journal Definition 5.1), with the
constant `¼` and the radius `ρ/2` in place of the paper's `½` and `r*/8`; the constants are not
used downstream. The lower bound is positive because the distinguished conjugate heat flow of a
pair has full support (the field `MetricFlowPair.fullSupport`).

## Main results

- `MetricFlowPair.conjugate_measure_ball_pos`: full support gives every open ball of positive
  radius positive mass.
- `MetricFlowPair.exists_measure_ball_ge_of_isHCenter`: near a time `T`, the conjugate heat
  measure of the ball of radius `ρ` about any `H`-centre of a point `x ∈ X_T` is at least
  `m = ¼ μ_T(B(x, ρ/2)) > 0`, for elapsed times below `δ = ρ²/(16 (H + 1))`.

## Proof

Every `y ∈ B(x, ρ/2)` sends mass at least `¼` into `B(z, ρ)`: by the triangle inequality for the
primal `W₁` distance, the centre bound `d_{W₁}(δ_z, ν_{x;s}) ≤ √(H (T - s)) ≤ ρ/4` and the
`1`-Lipschitz bound `d_{W₁}(ν_{x;s}, ν_{y;s}) ≤ d(x, y) < ρ/2`, the first moment of `ν_{y;s}`
about `z` is at most `3ρ/4`, so Markov's inequality leaves mass at most `¾` outside `B(z, ρ)`.
The reproduction formula `μ_s = ∫ ν_{y;s} dμ_T(y)` then gives the bound.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set Metric
open scoped ENNReal NNReal

universe u

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I : Set ℝ}

/-- **Full support gives positive ball mass**: the distinguished conjugate heat measure of a metric
flow pair (journal Definition 5.1) gives every open ball of positive radius positive mass. -/
theorem conjugate_measure_ball_pos (P : MetricFlowPair.{u} I) (T : P.times)
    (x : P.flow.Slice T) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (P.conjugate.probability T : Measure (P.flow.Slice T)) (ball x ρ) := by
  have hx : x ∈ (P.conjugate.probability T : Measure (P.flow.Slice T)).support :=
    (P.fullSupport T).symm ▸ mem_univ x
  exact (Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hρ)

/-- Every point of `B(x, ρ/2)` sends mass at least `¼` into the ball `B(z, ρ)` about an
`H`-centre `z` of `x`, once `√(H (T - s)) ≤ ρ/4`. -/
private theorem inv_four_le_kernel_ball_of_isHCenter (P : MetricFlowPair.{u} I) (H : ℝ≥0)
    {s T : P.times} (hsT : s ≤ T) {x : P.flow.Slice T} {z : P.flow.Slice s}
    (hz : P.flow.IsHCenter H s T hsT x z) {ρ : ℝ} (hρ : 0 < ρ)
    (hsqrt : Real.sqrt ((H : ℝ) * ((T : ℝ) - s)) ≤ ρ / 4) {y : P.flow.Slice T}
    (hy : y ∈ ball x (ρ / 2)) : 4⁻¹ ≤ P.flow.kernel s T hsT y (ball z ρ) := by
  set ν : Measure (P.flow.Slice s) := P.flow.kernel s T hsT y
  have hB : MeasurableSet (ball z ρ) := isOpen_ball.measurableSet
  have h1 := P.flow.wassersteinOnePrimal_le_of_isHCenter s T hsT hz
  have h2 := P.flow.wassersteinOnePrimal_kernel_le_edist s T hsT x y
  have h3 := wassersteinOnePrimal_triangle (Measure.dirac z).toProbabilityMeasure
    (P.flow.kernelProbability s T hsT x) (P.flow.kernelProbability s T hsT y)
  rw [wassersteinOnePrimal_dirac] at h3
  have hW : ∫⁻ w, edist z w ∂ν ≤ ENNReal.ofReal (3 * ρ / 4) := by
    have hy' : edist x y ≤ ENNReal.ofReal (ρ / 2) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact (mem_ball.1 hy).le)
    calc ∫⁻ w, edist z w ∂ν = ∫⁻ w, edist z w ∂(P.flow.kernelProbability s T hsT y :
          Measure (P.flow.Slice s)) := rfl
      _ ≤ _ := h3
      _ ≤ ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((T : ℝ) - s))) + ENNReal.ofReal (ρ / 2) :=
          add_le_add h1 (h2.trans hy')
      _ ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hsqrt) le_rfl
      _ = ENNReal.ofReal (3 * ρ / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring
  have hM := mul_meas_ge_le_lintegral₀ (μ := ν) (measurable_edist_right (x := z)).aemeasurable
    (ENNReal.ofReal ρ)
  have hcompl : (ball z ρ)ᶜ ⊆ {w | ENNReal.ofReal ρ ≤ edist z w} := by
    intro w hw
    simp only [mem_compl_iff, mem_ball, not_lt] at hw
    simp only [Set.mem_ofPred_eq, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by rwa [dist_comm])
  have hc : ν (ball z ρ)ᶜ ≤ ENNReal.ofReal (3 / 4) := by
    have h4 : ENNReal.ofReal ρ * ν (ball z ρ)ᶜ ≤ ENNReal.ofReal (3 * ρ / 4) :=
      (mul_le_mul_right (measure_mono hcompl) _).trans (hM.trans hW)
    rw [show 3 * ρ / 4 = ρ * (3 / 4) by ring, ENNReal.ofReal_mul hρ.le] at h4
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hρ).ne' ENNReal.ofReal_ne_top).1 h4
  have hsum : ν (ball z ρ) + ν (ball z ρ)ᶜ = 1 := by
    rw [measure_add_measure_compl hB, measure_univ]
  have h14 : (4⁻¹ : ℝ≥0∞) + ENNReal.ofReal (3 / 4) = 1 := by
    rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc (4⁻¹ : ℝ≥0∞) = 1 - ENNReal.ofReal (3 / 4) := by
        rw [← h14, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    _ ≤ 1 - ν (ball z ρ)ᶜ := tsub_le_tsub_left hc 1
    _ = ν (ball z ρ) := by
        rw [← hsum, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]

/-- **Ball mass about `H`-centres** (the first step of the proof of journal Claim 9.23.2, with the
constants `¼` and `ρ/2` in place of `½` and `r*/8`): for a metric flow pair, a time `T`, a point
`x ∈ X_T` and `ρ > 0`, there are `m > 0` and `δ > 0` such that for every earlier time `s` with
`T - s < δ` and every `H`-centre `z` of `x` at `s`, `μ_s(B(z, ρ)) ≥ m`. The proof takes
`m = ¼ μ_T(B(x, ρ/2))`, positive by full support, and `δ = ρ²/(16 (H + 1))`. No `H`-concentration
of the flow is assumed: the bound is about the given centre. -/
theorem exists_measure_ball_ge_of_isHCenter (P : MetricFlowPair.{u} I) (H : ℝ≥0) (T : P.times)
    (x : P.flow.Slice T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (s : P.times) (hsT : s ≤ T), (T : ℝ) - s < δ →
      ∀ z : P.flow.Slice s, P.flow.IsHCenter H s T hsT x z →
        m ≤ (P.conjugate.probability s : Measure (P.flow.Slice s)) (ball z ρ) := by
  set μT : Measure (P.flow.Slice T) := (P.conjugate.probability T : Measure (P.flow.Slice T))
  refine ⟨4⁻¹ * μT (ball x (ρ / 2)),
    ENNReal.mul_pos (by norm_num) (P.conjugate_measure_ball_pos T x (half_pos hρ)).ne',
    ρ ^ 2 / (16 * ((H : ℝ) + 1)), by positivity, ?_⟩
  intro s hsT hδ z hz
  have hH : (0 : ℝ) ≤ H := H.2
  have hsqrt : Real.sqrt ((H : ℝ) * ((T : ℝ) - s)) ≤ ρ / 4 := by
    have hΔ : 0 ≤ (T : ℝ) - s := sub_nonneg.2 hsT
    rw [Real.sqrt_le_left (by linarith)]
    have h1 : (H : ℝ) * ((T : ℝ) - s) ≤ ((H : ℝ) + 1) * ((T : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (by linarith) hΔ
    have h2 : ((H : ℝ) + 1) * ((T : ℝ) - s) ≤ ((H : ℝ) + 1) * (ρ ^ 2 / (16 * ((H : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hδ.le (by linarith)
    have h3 : ((H : ℝ) + 1) * (ρ ^ 2 / (16 * ((H : ℝ) + 1))) = (ρ / 4) ^ 2 := by
      field_simp
      ring
    linarith
  have hB : MeasurableSet (ball z ρ) := isOpen_ball.measurableSet
  calc 4⁻¹ * μT (ball x (ρ / 2))
      = ∫⁻ _ in ball x (ρ / 2), 4⁻¹ ∂μT := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in ball x (ρ / 2), P.flow.kernel s T hsT y (ball z ρ) ∂μT :=
        setLIntegral_mono ((P.flow.kernel s T hsT).measurable_coe hB)
          fun y hy => inv_four_le_kernel_ball_of_isHCenter P H hsT hz hρ hsqrt hy
    _ ≤ ∫⁻ y, P.flow.kernel s T hsT y (ball z ρ) ∂μT := setLIntegral_le_lintegral _ _
    _ = (P.conjugate.probability s : Measure (P.flow.Slice s)) (ball z ρ) := by
        rw [P.conjugate.reproduction s T hsT,
          Measure.bind_apply hB (P.flow.kernel s T hsT).measurable.aemeasurable]

end Bamler.MetricFlowPair
