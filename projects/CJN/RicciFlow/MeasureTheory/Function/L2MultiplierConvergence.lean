/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.BoundedL2Multiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded scalar cutoffs converging almost everywhere to one converge
strongly to the identity as multiplication operators on the actual L2 space.
Dominated convergence uses the original squared L2 representative and does
not require finite total measure. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem tendsto_mulL2_of_pointwise_one {μ : Measure X} (χ : ℕ → X →ᵇ ℝ)
    (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1)) (u : Lp ℝ 2 μ) :
    Tendsto (fun n => (χ n).mulL2 μ u) atTop (𝓝 u) := by
  let F : ℕ → X → ℝ := fun n x => (χ n x * u x - u x) ^ 2
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((χ n).continuous.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable).sub
      (Lp.memLp u).aestronglyMeasurable).pow 2
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ u x ^ 2 := by
    apply Eventually.of_forall
    intro x
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hχsq : (χ n x - 1) ^ 2 ≤ 1 := by nlinarith [(hχ01 n x).1, (hχ01 n x).2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hχsq) (sq_nonneg (u x))]
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hχlim] with x hx
    simpa only [one_mul, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hx.mul_const (u x)).sub_const (u x)).pow 2
  have hInt : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => u x ^ 2) hF (Lp.memLp u).integrable_sq hbound hpoint
  have he (n : ℕ) : ‖(χ n).mulL2 μ u - u‖ ^ 2 = ∫ x, F n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((χ n).mulL2 μ u) u, coeFn_mulL2 (χ n) μ u] with x hx hn
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
    simp only [Pi.sub_apply, hn, F]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.tendsto 0 |>.comp hInt
  change Tendsto (fun n => Real.sqrt (∫ x, F n x ∂μ)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [← he, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hs
end BoundedContinuousFunction
