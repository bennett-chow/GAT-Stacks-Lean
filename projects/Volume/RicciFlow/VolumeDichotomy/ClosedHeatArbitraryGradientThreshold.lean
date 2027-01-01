/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.Gradient.Affine
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Two-pole heat estimates at an arbitrary positive gradient threshold -/
noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M]

/-- An ordinary gradient-excess estimate at slope one gives the same estimate
at every positive slope, with the original two measures and comparison constant. -/
theorem closedHeat_two_pole_bound_at_positive_threshold (g : SmoothRiemannianMetric I M)
    (μ ν vol : Measure M) (C r : ℝ)
    (unit : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
        (1 + C * ∫ x, max (Real.sqrt (normGradSqFun g f x) - 1) 0 ∂vol) * r)
    {L : ℝ} (hL : 0 < L) (f : M → ℝ) (sf : ContMDiff I 𝓘(ℝ) ∞ f) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      (L + C * ∫ x, max (Real.sqrt (normGradSqFun g f x) - L) 0 ∂vol) * r := by
  let a := L⁻¹
  have ha : 0 < a := inv_pos.mpr hL
  let u (x : M) := a * f x
  let e (x : M) := max (Real.sqrt (normGradSqFun g f x) - L) 0
  have eqn (x : M) : max (Real.sqrt (normGradSqFun g u x) - 1) 0 = a * e x := by
    change max (Real.sqrt (normGradSqFun g (fun y => a * f y) x) - 1) 0 = a * max _ 0
    rw [normGradSqFun_const_mul g (sf.mdifferentiable (by simp) x),
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,mul_max_of_nonneg _ _ ha.le,mul_zero,mul_sub]
    rw [show a * L = 1 from inv_mul_cancel₀ hL.ne']
  have bound := unit u (contMDiff_const.mul sf)
  simp only [eqn,u,integral_const_mul,← mul_sub,abs_mul,abs_of_pos ha] at bound
  apply (mul_le_mul_iff_right₀ ha).mp
  calc
    a * |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ (1 + C * (a * ∫ x, e x ∂vol)) * r := bound
    _ = a * ((L + C * ∫ x, e x ∂vol) * r) := by
      rw [← show a * L = 1 from inv_mul_cancel₀ hL.ne']
      ring

end RicciFlow.VolumeDichotomy
