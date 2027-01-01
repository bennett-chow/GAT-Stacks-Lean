/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData

/-!
# Gradient norm and covariant acceleration

Metric compatibility and Hessian symmetry identify the gradient of
squared gradient norm with twice the actual Levi-Civita acceleration.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
/-- The gradient of the squared gradient norm equals twice its covariant acceleration. -/
theorem gradient_normGradSq_eq_two_covariantGradient
    (g : SmoothRiemannianMetric I M) (X : C^∞⟮I, M; ℝ⟯) (x : M) :
    gradientFun g (normGradSqFun g X) x =
      (2 : ℝ) • ((LeviCivita g).toFun (gradG g X) x (gradG g X x)) := by
  apply tangentFlatLinear_injective g x
  ext v
  change g.inner x (gradientFun g (normGradSqFun g X) x) v =
    g.inner x ((2 : ℝ) • ((LeviCivita g).toFun (gradG g X) x (gradG g X x))) v
  rw [inner_gradientFun]
  have hm := LeviCivita_isMetricCompatible g
    (gradG g X).mdifferentiableAt (gradG g X).mdifferentiableAt (Set.mem_univ x) v
  change mvfderiv I (normGradSqFun g X) x v =
    g.inner x ((LeviCivita g).toFun (gradG g X) x v) (gradG g X x) +
      g.inner x (gradG g X x) ((LeviCivita g).toFun (gradG g X) x v) at hm
  rw [hm, g.symm x (gradG g X x)]
  have hh := hessFun_symm_of_boundaryless g X.contMDiff x v (gradG g X x)
  rw [hessFun_eq_cov_grad g X.contMDiff, hessFun_eq_cov_grad g X.contMDiff] at hh
  change g.inner x ((LeviCivita g).toFun (gradG g X) x v) (gradG g X x) =
    g.inner x ((LeviCivita g).toFun (gradG g X) x (gradG g X x)) v at hh
  rw [hh]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end DifferentialGeometry.Geometry.Operator

