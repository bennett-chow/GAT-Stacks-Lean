/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The actual induced-gradient energy of the potential cutoff

An isometric immersion decreases the squared norm of the gradient of a
restricted scalar. The chain rule then supplies the exact coefficient `4⁻⁴`
for `exp (-f / 4)`. A reciprocal-Jacobian fiber energy and an UPPER Jacobian
bound control its intrinsic fourth-gradient energy. No oscillation estimate or
gradient projection identity is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Cauchy--Schwarz and the actual differential chain rule prove the gradient
projection inequality for an isometric immersion; surjectivity is unnecessary. -/
theorem gradient_restriction_sq_le_of_isometric_immersion
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {ι : N → M} {f : M → ℝ} {x : N}
    (hι : MDifferentiableAt J I ι x) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (ι x))
    (hmetric : ∀ v w, g.inner (ι x) (mfderiv J I ι x v) (mfderiv J I ι x w) = h.inner x v w) :
    normGradSqFun h (f ∘ ι) x ≤ normGradSqFun g f (ι x) := by
  let W := gradientFun h (f ∘ ι) x
  let V := gradientFun g f (ι x)
  have hp : h.inner x W W = g.inner (ι x) V (mfderiv J I ι x W) := by
    rw [inner_gradientFun, mvfderiv_comp_apply x hf hι W, ← inner_gradientFun]
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g (ι x) V
    (mfderiv J I ι x W)
  rw [← hp, hmetric] at hcs
  have hw := metric_inner_self_nonneg h x W
  have hv := metric_inner_self_nonneg g (ι x) V
  change h.inner x W W ≤ g.inner (ι x) V V
  nlinarith

/-- The actual fourth-gradient density of `exp(-f/4)` on an isometrically
immersed fiber is at most `4⁻⁴ |∇f|⁴ exp(-f)` in the original ambient metric. -/
theorem potential_cutoff_gradient_fourth_le_of_isometric_immersion
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {ι : N → M} {f : M → ℝ} {x : N}
    (hι : MDifferentiableAt J I ι x) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (ι x))
    (hmetric : ∀ v w, g.inner (ι x) (mfderiv J I ι x v) (mfderiv J I ι x w) = h.inner x v w) :
    (normGradSqFun h (fun z => Real.exp (-f (ι z) / 4)) x) ^ 2 ≤
      (1 / 256 : ℝ) * (normGradSqFun g f (ι x)) ^ 2 * Real.exp (-f (ι x)) := by
  let φ : ℝ → ℝ := fun z => Real.exp (-z / 4)
  have hφ : HasDerivAt φ (-(1 / 4 : ℝ) * Real.exp (-f (ι x) / 4)) (f (ι x)) := by
    convert (((hasDerivAt_id (f (ι x))).neg.div_const 4).exp) using 1 <;>
      simp only [φ, Pi.neg_apply, id_eq, neg_div, neg_mul, one_div, mul_comm]
  have hg := gradientFun_comp h hφ.differentiableAt (hf.comp x hι)
  simp only [Function.comp_apply] at hg
  rw [hφ.deriv] at hg
  have hnorm : normGradSqFun h (fun z => Real.exp (-f (ι z) / 4)) x =
      (-(1 / 4 : ℝ) * Real.exp (-f (ι x) / 4)) ^ 2 * normGradSqFun h (f ∘ ι) x := by
    change h.inner x (gradientFun h (fun z => φ ((f ∘ ι) z)) x)
      (gradientFun h (fun z => φ ((f ∘ ι) z)) x) = _
    simp only [Function.comp_apply]
    rw [hg, SmoothRiemannianMetric.metric_inner_smul_self]
    rfl
  have he : Real.exp (-f (ι x) / 4) ^ 4 = Real.exp (-f (ι x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hp := gradient_restriction_sq_le_of_isometric_immersion g h hι hf hmetric
  have hsq : normGradSqFun h (f ∘ ι) x ^ 2 ≤ normGradSqFun g f (ι x) ^ 2 :=
    (sq_le_sq₀ (metric_inner_self_nonneg h x _) (metric_inner_self_nonneg g (ι x) _)).mpr hp
  rw [hnorm]
  have hid (a b : ℝ) : ((-(1 / 4 : ℝ) * a) ^ 2 * b) ^ 2 = (1 / 256 : ℝ) * a ^ 4 * b ^ 2 := by ring
  rw [hid, he]
  nlinarith [mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ (1 / 256 : ℝ) * Real.exp (-f (ι x)) by positivity)]

/-- On a patch of the SAME immersed fiber, an upper bound for its original
spatial Jacobian turns the reciprocal-Jacobian energy into the intrinsic
fourth-gradient energy of the actual potential cutoff. The measure may be
the actual induced Riemannian area; no integrability or finiteness is hidden. -/
theorem lintegral_potential_cutoff_gradient_fourth_le_inverse_jacobian_energy
    [MeasurableSpace N] (μ : Measure N)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {ι : N → M} {f : M → ℝ} {A : Set N} (hA : MeasurableSet A)
    (hι : ∀ x ∈ A, MDifferentiableAt J I ι x)
    (hf : ∀ x ∈ A, MDifferentiableAt I 𝓘(ℝ, ℝ) f (ι x))
    (hmetric : ∀ x ∈ A, ∀ v w,
      g.inner (ι x) (mfderiv J I ι x v) (mfderiv J I ι x w) = h.inner x v w)
    (jac : N → ℝ) {Jmax : ℝ}
    (hjac : ∀ x ∈ A, 0 < jac x ∧ jac x ≤ Jmax) :
    (∫⁻ x in A, ENNReal.ofReal
      ((normGradSqFun h (fun z => Real.exp (-f (ι z) / 4)) x) ^ 2) ∂μ) ≤
      (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) *
        ∫⁻ x in A, ENNReal.ofReal
          ((normGradSqFun g f (ι x)) ^ 2 * Real.exp (-f (ι x))) /
            ENNReal.ofReal (jac x) ∂μ := by
  have hpoint : ∀ᵐ x ∂μ.restrict A,
      ENNReal.ofReal ((normGradSqFun h (fun z => Real.exp (-f (ι z) / 4)) x) ^ 2) ≤
        (ENNReal.ofReal (1 / 256 : ℝ) * ENNReal.ofReal Jmax) *
          (ENNReal.ofReal ((normGradSqFun g f (ι x)) ^ 2 * Real.exp (-f (ι x))) /
            ENNReal.ofReal (jac x)) := by
    filter_upwards [ae_restrict_mem hA] with x hx
    let w := ENNReal.ofReal ((normGradSqFun g f (ι x)) ^ 2 * Real.exp (-f (ι x)))
    let j := ENNReal.ofReal (jac x)
    have hj : j ≠ 0 := (ENNReal.ofReal_pos.mpr (hjac x hx).1).ne'
    have hv := potential_cutoff_gradient_fourth_le_of_isometric_immersion
      g h (hι x hx) (hf x hx) (hmetric x hx)
    calc
      _ ≤ ENNReal.ofReal (1 / 256 : ℝ) * w := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [mul_assoc] using hv
      _ = ENNReal.ofReal (1 / 256 : ℝ) * (j * (w / j)) := by
        rw [ENNReal.mul_div_cancel hj ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (1 / 256 : ℝ) * (ENNReal.ofReal Jmax * (w / j)) :=
        mul_le_mul_right (mul_le_mul_left
          (ENNReal.ofReal_le_ofReal (hjac x hx).2) (w / j)) _
      _ = _ := (mul_assoc _ _ _).symm
  exact (lintegral_mono_ae hpoint).trans_eq
    (lintegral_const_mul' _ _ (by finiteness))

end RicciFlow.Analysis.Manifold
