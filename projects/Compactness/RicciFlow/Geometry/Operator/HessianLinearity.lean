/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-!
# Linearity of the actual intrinsic Hessian

Additivity uses genuine smooth functions, so it does not assert an invalid
linearity law for totalized derivatives at arbitrary nonsmooth functions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Hessian is additive on smooth scalar functions. -/
theorem hessTensorAt_add (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    hessTensorAt g (fun y => f y + h y) x = hessTensorAt g f x + hessTensorAt g h x := by
  have hg : (fun y => gradFun g (fun z => f z + h z) y) =
      (fun y => gradFun g f y) + (fun y => gradFun g h y) := by
    funext y
    exact gradFun_add g (hf.mdifferentiable (by simp) y) (hh.mdifferentiable (by simp) y)
  ext V
  have hv : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hv, add_apply]
  simp only [hessTensorAt_apply]
  rw [hessFun_eq_cov_grad g (show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => f y + h y) from hf.add hh),
    hessFun_eq_cov_grad g hf, hessFun_eq_cov_grad g hh]
  rw [hg, (LeviCivita g).isCovariantDerivativeOnUniv.add
    ((gradFun_contMDiff_total_section g hf).contMDiffAt.mdifferentiableAt (by simp))
    ((gradFun_contMDiff_total_section g hh).contMDiffAt.mdifferentiableAt (by simp))]
  simp only [add_apply, map_add]

omit [I.Boundaryless] [T2Space M] in
/-- Scalar multiplication commutes with the actual Hessian tensor. -/
theorem hessTensorAt_smul (g : SmoothRiemannianMetric I M) (c : ℝ) (f : M → ℝ)
    (x : M) : hessTensorAt g (c • f) x = c • hessTensorAt g f x := by
  ext V
  have hv : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hv, smul_apply, hessTensorAt_apply, hessTensorAt_apply]
  simp only [hessFun_smul, Pi.smul_apply, LinearMap.smul_apply]

end DifferentialGeometry.Geometry.Operator
