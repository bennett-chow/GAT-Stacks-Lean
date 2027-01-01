/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianLocalComposition
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Local differential and Hessian bounds after a scalar profile -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Both derivative orders of a locally smooth scalar composition are bounded
using the actual differential and Hessian of the inner function. -/
theorem local_profile_derivative_bounds (g : SmoothRiemannianMetric I M)
    {φ : ℝ → ℝ} {u : M → ℝ} {U : Set M} {x : M}
    (hφ : ContDiff ℝ ∞ φ) (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U)
    (hx : x ∈ U) {D₁ D₂ L H : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hφ₁ : |deriv φ (u x)| ≤ D₁) (hφ₂ : |deriv (deriv φ) (u x)| ≤ D₂)
    (Y : TangentSpace I x)
    (hdu : |mvfderiv I u x Y| ≤ L * Real.sqrt (g.inner x Y Y))
    (hhu : |hessFun g u x Y Y| ≤ H * g.inner x Y Y) :
    |mvfderiv I (fun y => φ (u y)) x Y| ≤ D₁ * L * Real.sqrt (g.inner x Y Y) ∧
    |hessFun g (fun y => φ (u y)) x Y Y| ≤ (D₂ * L ^ 2 + D₁ * H) * g.inner x Y Y := by
  have hdiff := (hu x hx).contMDiffAt (hU.mem_nhds hx)
  have hd : mvfderiv I (fun y => φ (u y)) x Y = deriv φ (u x) * mvfderiv I u x Y := by
    rw [← inner_gradientFun, gradientFun_comp g
      (hφ.differentiable (by simp) _) (hdiff.mdifferentiableAt (by simp))]
    rw [map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
  have hq : 0 ≤ g.inner x Y Y := metric_inner_self_nonneg g x Y
  have hdsq : |mvfderiv I u x Y| * |mvfderiv I u x Y| ≤ L ^ 2 * g.inner x Y Y := by
    have h := mul_self_le_mul_self (abs_nonneg _) hdu
    nlinarith [Real.sq_sqrt hq]
  constructor
  · rw [hd, abs_mul]
    calc
      _ ≤ D₁ * (L * Real.sqrt (g.inner x Y Y)) :=
        mul_le_mul hφ₁ hdu (abs_nonneg _) hD₁
      _ = _ := by ring
  · rw [hessian_comp_of_contMDiffOn g hφ hU hu hx]
    calc
      _ ≤ |deriv (deriv φ) (u x) * mvfderiv I u x Y * mvfderiv I u x Y| +
          |deriv φ (u x) * hessFun g u x Y Y| := abs_add_le _ _
      _ = |deriv (deriv φ) (u x)| * (|mvfderiv I u x Y| * |mvfderiv I u x Y|) +
          |deriv φ (u x)| * |hessFun g u x Y Y| := by rw [abs_mul, abs_mul, abs_mul]; ring
      _ ≤ D₂ * (L ^ 2 * g.inner x Y Y) + D₁ * (H * g.inner x Y Y) :=
        add_le_add (mul_le_mul hφ₂ hdsq (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD₂)
          (mul_le_mul hφ₁ hhu (abs_nonneg _) hD₁)
      _ = _ := by ring

end RicciFlow.Geometry.Operator
