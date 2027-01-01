/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.TentBlock
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Equality in the normalized block test on the real line -/

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace Real

/-- A quadratic family saturating both block estimates for every positive width. -/
theorem tent_line_eq (y d : ℝ) (hd : 0 < d) :
    tentSlope (fun r => y * r + r ^ 2 / 4) d = y ∧
    tentDiagonal (fun r => y * r + r ^ 2 / 4) d = 1 / 8 := by
  constructor
  · unfold tentSlope
    simp only [show ∀ r : ℝ, y * r + r ^ 2 / 4 - (y * -r + (-r) ^ 2 / 4) =
      (2 * y) * r from fun r => by ring]
    rw [intervalIntegral.integral_const_mul, integral_id]
    field_simp
    ring
  · unfold tentDiagonal
    field_simp
    ring

end Real

namespace MeasureTheory

/-- The identity realizes the coefficient one. The entire block at direction
`v` and last parameter `s` evaluates to half the square of their difference. -/
theorem hasPositiveBlockLimit_line (d : ℕ → ℝ) (hd : ∀ i, 0 < d i) :
    HasPositiveBlockLimit (volume : Measure ℝ) univ
      (fun i y => Real.tentSlope (fun r => y * r + r ^ 2 / 4) (d i))
      (fun y => y) (fun _ => ContinuousLinearMap.mul ℝ ℝ) 1 := by
  refine HasPositiveBlockLimit.of_tent (u := fun _ y r => y * r + r ^ 2 / 4)
    (d := d) (Eventually.of_forall fun i y _ => (Real.tent_line_eq y _ (hd i)).2.le) ?_
  intro φ hφ hc _ _ hi v
  have hv : (∫ y, fderiv ℝ φ y v * y) = -v := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := φ) (g := id) (v := v) (μ := volume)
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        continuous_id |>.integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_right))
      (by simpa using (hφ.continuous.integrable_of_hasCompactSupport hc
        (μ := volume)).mul_const v)
      ((hφ.continuous.mul continuous_id).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hφ.differentiable (by simp) x) (fun _ _ => differentiableAt_id)
    simp only [fderiv_id, ContinuousLinearMap.id_apply, integral_mul_const, hi, one_mul,
      id_eq] at h
    linarith
  have first (i : ℕ) (y : ℝ) := (Real.tent_line_eq y _ (hd i)).1
  have last (i : ℕ) (y : ℝ) := (Real.tent_line_eq y _ (hd i)).2
  refine ⟨fun _ => v * v, ?_, ?_, ?_, ?_⟩
  · change Tendsto _ _ (𝓝 (∫ y, φ y * (v * v)))
    rw [integral_mul_const, hi, one_mul]
    exact tendsto_const_nhds
  · simp only [first]
    exact tendsto_const_nhds
  · simp only [last]
    exact Eventually.of_forall fun _ => (hφ.continuous.integrable_of_hasCompactSupport
      hc).mul_const _
  · intro s
    filter_upwards with i
    simp only [first, last, hv, integral_mul_const, hi, one_mul]
    nlinarith [sq_nonneg (v - s)]

end MeasureTheory
