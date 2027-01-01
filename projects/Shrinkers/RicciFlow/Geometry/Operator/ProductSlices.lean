/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ProductDerivative
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
/-! # Product gradients of functions depending on both factors

The slice functions retain dependence on the fixed coordinate of the other
factor. No separated-variables assumption is made.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- The gradient of a coupled product function is the pair of slice gradients. -/
theorem gradFun_product_slices
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : M × N → ℝ} {x : M × N} (hu : MDifferentiableAt (I.prod J) 𝓘(ℝ) u x) :
    gradFun (g.prod h) u x =
      (gradFun g (fun p => u (p, x.2)) x.1, gradFun h (fun q => u (x.1, q)) x.2) := by
  symm
  apply gradFun_unique (g.prod h)
  intro v
  let vM : TangentSpace I x.1 := v.1
  let vN : TangentSpace J x.2 := v.2
  let vh : TangentSpace (I.prod J) x := (vM, 0)
  let vv : TangentSpace (I.prod J) x := (0, vN)
  let w : TangentSpace (I.prod J) x :=
    (gradFun g (fun p => u (p, x.2)) x.1, gradFun h (fun q => u (x.1, q)) x.2)
  change (g.prod h).inner x w v = _
  rw [SmoothRiemannianMetric.prod_inner]
  change g.inner x.1 (gradFun g (fun p => u (p, x.2)) x.1) vM +
    h.inner x.2 (gradFun h (fun q => u (x.1, q)) x.2) vN = _
  rw [gradFun_metricDual_mvfderiv, gradFun_metricDual_mvfderiv]
  have hfst : mvfderiv I (fun p => u (p, x.2)) x.1 vM =
      mvfderiv (I.prod J) u x vh := mvfderiv_prod_mk_left hu vM
  have hsnd : mvfderiv J (fun q => u (x.1, q)) x.2 vN =
      mvfderiv (I.prod J) u x vv := mvfderiv_prod_mk_right hu vN
  rw [hfst, hsnd, ← map_add]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

/-- Orthogonality of the two factors splits the squared gradient norm. -/
theorem normGradSqFun_product_slices
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : M × N → ℝ} {x : M × N} (hu : MDifferentiableAt (I.prod J) 𝓘(ℝ) u x) :
    normGradSqFun (g.prod h) u x =
      normGradSqFun g (fun p => u (p, x.2)) x.1 +
      normGradSqFun h (fun q => u (x.1, q)) x.2 := by
  simp only [normGradSqFun_def, gradFun_product_slices g h hu]
  exact SmoothRiemannianMetric.prod_inner g h x _ _

end DifferentialGeometry.Geometry.Operator
