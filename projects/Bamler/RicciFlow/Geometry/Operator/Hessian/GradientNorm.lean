/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection

/-!
# Hessian control of the gradient-square derivative

These intrinsic slice identities supply the weighted fourth-power gradient
estimate in Bamler III `eq_nabf4_nab2f2`. No Ricci-flow equation is involved.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The derivative of the gradient square in any tangent direction is
twice the Hessian paired with that direction and the gradient. -/
theorem inner_gradient_normGradSq_eq_two_hess_apply
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    g.inner x (gradientFun g (normGradSqFun g f) x) v =
      2 * hessFun g f x v (gradientFun g f x) := by
  have hg := (gradFun_contMDiff_total g hf).mdifferentiable (by simp) x
  have hh := (LeviCivita_isMetricCompatible g).mvfderiv_inner v hg hg
  rw [inner_gradientFun]
  change mvfderiv I (normGradSqFun g f) x v = 2 * hessFun g f x v (gradFun g f x)
  calc
    _ = g.inner x ((LeviCivita g).toFun (gradFun g f) x v) (gradFun g f x) +
        g.inner x (gradFun g f x) ((LeviCivita g).toFun (gradFun g f) x v) := hh
    _ = _ := by
      rw [g.symm x (gradFun g f x), ← hessFun_eq_cov_grad g hf]
      ring

/-- The gradient-square derivative along the gradient is twice the Hessian
applied to that same gradient pair. -/
theorem inner_gradient_normGradSq_eq_two_hess
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    g.inner x (gradientFun g (normGradSqFun g f) x) (gradientFun g f x) =
      2 * hessFun g f x (gradientFun g f x) (gradientFun g f x) :=
  inner_gradient_normGradSq_eq_two_hess_apply g hf x _

/-- The Laplacian square is bounded by dimension times the intrinsic
Hessian square, including dimension zero. -/
theorem laplacian_sq_le_dim_mul_normSq_hessTensorAt
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    (laplacian (LeviCivita g) g f x) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x 2 (hessTensorAt g f x) := by
  have hn : normSq0S g x 2 (hessTensorAt g f x) = chartHessFrobeniusSq g f x := by
    rw [← hessianSec_eq_hessTensorAt g hf x]
    exact hessSec_normSq g hf x
  rw [hn, laplacian_levi_eq g hf]
  exact Integral.DivergenceTheorem.laplacian_sq_le_dim_mul_hessianFrobeniusSq_of_boundaryless g hf x

/-- The squared norm of the intrinsic Hessian of a smooth function is smooth. -/
theorem normSq_hessTensorAt_contMDiff
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => normSq0S g x 2 (hessTensorAt g f x)) := by
  have hh := Tensor.RSTensor.normSq0S_smooth g (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  simpa only [hessianSec_eq_hessTensorAt] using hh

omit [I.Boundaryless] [T2Space M] in
/-- Tensor Cauchy--Schwarz controls the Hessian evaluated on two copies of
the gradient by its intrinsic norm times the gradient square. -/
theorem abs_hess_gradient_le_sqrt_normSq_mul_normGradSq
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    |hessFun g f x (gradientFun g f x) (gradientFun g f x)| ≤
      Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) * normGradSqFun g f x := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have hh := abs_apply_le_sqrt_normSq0S g x 2 B hB (hessTensorAt g f x)
    (vec2 (gradientFun g f x) (gradientFun g f x))
  rw [hessTensorAt_apply] at hh
  simp only [Fin.prod_univ_two, vec2, ite_self] at hh
  have he : Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) *
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) =
      normGradSqFun g f x := Real.mul_self_sqrt (normGradSqFun_nonneg g f x)
  rwa [he] at hh

end DifferentialGeometry.Geometry.Operator
