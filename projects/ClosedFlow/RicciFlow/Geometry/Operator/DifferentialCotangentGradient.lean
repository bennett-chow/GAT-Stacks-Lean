/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization

/-! # Actual differentials, their metric duals, and gradient pairings

The canonical cotangent sharp sends the actual totalized differential to the
actual gradient. The cotangent metric and evaluation recover the corresponding
metric pairing and manifold derivative, without regularity hypotheses on the
functions. This is the pointwise differential identity underlying the gradient
Gram pairing in Bamler, arXiv:2009.03243v2, §17.2, `eq_omega_l_def` and the proof
of `Lem_transformation_estimates` (the unnumbered squared-wedge Gram identity).
-/

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sharp_differential_eq_gradient
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    cotangentSharp g x (differential1FormFun (I := I) f x) =
      gradientFun g f x := by
  apply (metricFlatEquiv g x).injective
  ext v
  change g.inner x (cotangentSharp g x (differential1FormFun (I := I) f x)) v =
    g.inner x (gradientFun g f x) v
  rw [cotangentSharp_inner, cotangentToDual_apply]
  exact differential1FormFun_apply_eq_inner_gradientFun g f x v

/-- The actual differential has the actual gradient as its canonical metric dual;
its cotangent metric pairing and evaluation agree with the gradient pairing and
manifold derivative. The derivative convention is totalized, so the functions
need no differentiability assumption. -/
theorem differential1FormFun_sharp_inner_apply
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    cotangentSharp g x (differential1FormFun (I := I) f x) =
      gradientFun g f x ∧
    (cotangentMetricData g x).inner
      (differential1FormFun (I := I) f x)
      (differential1FormFun (I := I) h x) =
      g.inner x (gradientFun g f x) (gradientFun g h x) ∧
    ∀ v : TangentSpace I x,
      cotangentToCLM (I := I) (differential1FormFun (I := I) f x) v =
        mvfderiv (I := I) f x v := by
  refine ⟨sharp_differential_eq_gradient g f x, ?_, ?_⟩
  · rw [cotangentMetricData_inner, cotangentInner_eq_sharp,
      sharp_differential_eq_gradient, sharp_differential_eq_gradient]
  · intro v
    exact differential1FormFun_apply_eq_mvfderiv f x v

end DifferentialGeometry.Geometry.Operator
