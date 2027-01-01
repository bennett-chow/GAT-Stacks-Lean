/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # The intrinsic Hessian product rule for geometric averaging -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Hessian product rule retains both mixed differential terms. -/
theorem hessian_product (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => f y * h y) x v w =
      f x * hessFun g h x v w + h x * hessFun g f x v w +
      mvfderiv I f x v * mvfderiv I h x w +
      mvfderiv I h x v * mvfderiv I f x w := by
  have hgrad : (fun y => gradFun g (fun z => f z * h z) y) =
      f • (fun y => gradFun g h y) + h • (fun y => gradFun g f y) := by
    funext y
    exact gradientFun_mul g (hf.mdifferentiable (by simp) y)
      (hh.mdifferentiable (by simp) y)
  have hgf := (gradFun_contMDiff_total g hf).mdifferentiable (by simp) x
  have hgh := (gradFun_contMDiff_total g hh).mdifferentiable (by simp) x
  have hfd := hf.mdifferentiable (by simp) x
  have hhd := hh.mdifferentiable (by simp) x
  have hleft := congrArg (fun L => L v)
    ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz hgh hfd)
  have hright := congrArg (fun L => L v)
    ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz hgf hhd)
  have hprod : ContMDiff I 𝓘(ℝ) ∞ (fun y => f y * h y) := hf.mul hh
  rw [hessFun_eq_cov_grad g hprod, hgrad]
  rw [(LeviCivita g).isCovariantDerivativeOnUniv.add
    (hfd.smul_section hgh) (hhd.smul_section hgf)]
  simp only [add_apply]
  rw [hleft, hright]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul]
  rw [← hessFun_eq_cov_grad g hh x v w, ← hessFun_eq_cov_grad g hf x v w,
    inner_gradFun, inner_gradFun]
  change f x * hessFun g h x v w + mvfderiv I f x v * mvfderiv I h x w +
    (h x * hessFun g f x v w + mvfderiv I h x v * mvfderiv I f x w) = _
  ring

end RicciFlow.Geometry.Operator
