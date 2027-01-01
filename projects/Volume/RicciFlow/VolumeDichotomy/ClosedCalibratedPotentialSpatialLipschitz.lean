/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Spatial growth of the potential on a possibly incomplete regular slice -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A potential satisfying the normalized gradient bound has bounded growth in the
intrinsic distance even if its slice omits singular points. The positive shift makes
the square root smooth through the zero locus. -/
theorem calibrated_potential_shifted_sqrt_edist_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (sf : ContMDiff I 𝓘(ℝ) ∞ f) (bound : ∀ x, normGradSqFun g f x ≤ f x) (x y : M) :
    edist (Real.sqrt (1+f x)) (Real.sqrt (1+f y)) ≤ riemannianEDistOf g x y := by
  let G (a : ℝ) := Real.sqrt (1+a)
  have nonneg (z : M) := (normGradSqFun_nonneg g f z).trans (bound z)
  have pos (z : M) : 0 < 1+f z := by linarith only [nonneg z]
  have sG (z : M) : ContDiffAt ℝ ∞ G (f z) :=
    (Real.contDiffAt_sqrt (pos z).ne').comp _ (contDiffAt_const.add contDiffAt_id)
  have dg (z : M) : HasDerivAt G (1 / (2 * Real.sqrt (1+f z))) (f z) := by
    simpa only [G,Function.comp_def,mul_one] using (Real.hasDerivAt_sqrt (pos z).ne').comp (f z)
      ((hasDerivAt_id (f z)).const_add 1)
  have comp : ContMDiff I 𝓘(ℝ) ∞ (G ∘ f) := fun z => (sG z).contMDiffAt.comp z (sf z)
  have lip := edist_map_le_of_metric_mfderiv_bound g (C := 1) zero_lt_one
    (comp.of_le (by simp)) (fun z v => ?_) x y
  · simpa only [ENNReal.coe_one,one_mul,Function.comp_apply,G] using lip
  · have grad := gradientFun_comp g (dg z).differentiableAt (sf.mdifferentiableAt (by simp))
    change ‖mvfderiv I (G ∘ f) z v‖ ≤ _
    rw [Real.norm_eq_abs,← inner_gradientFun g]
    change |g.inner z (gradientFun g (fun a => G (f a)) z) v| ≤ _
    rw [grad,(dg z).deriv,map_smul,smul_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (1+f z)))]
    have cs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
      g z (gradientFun g f z) v
    have upper : Real.sqrt (normGradSqFun g f z) ≤ 2 * Real.sqrt (1+f z) := by
      have h := Real.sqrt_le_sqrt ((bound z).trans (show f z ≤ 1+f z by linarith))
      linarith only [h,Real.sqrt_nonneg (1+f z)]
    have factor : 1 / (2 * Real.sqrt (1+f z)) * Real.sqrt (normGradSqFun g f z) ≤ 1 := by
      rw [one_div,inv_mul_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (pos z))),mul_one]
      exact upper
    calc
      _ ≤ 1 / (2 * Real.sqrt (1+f z)) *
          (Real.sqrt (normGradSqFun g f z) * Real.sqrt (g.inner z v v)) :=
        mul_le_mul_of_nonneg_left cs (by positivity)
      _ ≤ 1 * Real.sqrt (g.inner z v v) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right factor (Real.sqrt_nonneg _)

end RicciFlow.VolumeDichotomy
