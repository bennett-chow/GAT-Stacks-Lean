/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! Tensor Hessian compatibility with constant multiples of scalar gradients. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- If two smooth scalar gradients differ by a constant factor, their actual
Levi-Civita Hessian tensors differ by the same factor. -/
theorem hessianSec_eq_smul_of_gradient_eq (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (a : ℝ)
    (hgrad : ∀ y, gradFun g f y = a • gradFun g h y) (x : M) :
    hessianSec (metricCov g) (metricCov_smooth g) f hf x =
      a • hessianSec (metricCov g) (metricCov_smooth g) h hh x := by
  have hfields : (fun y => gradientFun g f y) = a • (fun y => gradientFun g h y) := by
    funext y
    simpa only [Pi.smul_apply, gradient_eq_gradFun] using hgrad y
  apply tensor0SSpace_ext
  intro v
  have hv : vec2 (I := I) (v 0) (v 1) = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, Tensor0SSpace.smul_apply]
  rw [hessSec_inner_cov (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf,
    hessSec_inner_cov (metricCov g) (metricCov_smooth g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) h hh, hfields,
    (metricCov g).isCovariantDerivativeOnUniv.smul_const a (gradientFun_mdiffAt g hh x)]
  simp only [smul_apply, map_smul, smul_eq_mul]

/-- The unbundled Hessian used for splitting maps agrees with the smooth tensor
section. This bridge keeps entropy energies independent of smoothness proofs. -/
theorem hessTensorAt_eq_hessianSec [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessTensorAt g f x = hessianSec (metricCov g) (metricCov_smooth g) f hf x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply tensor0SSpace_ext
  intro v
  have hv : v = vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessSec_inner_cov (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf, hessFun_eq_cov_grad g hf]
  rfl

end RicciFlow.Geometry.Operator
