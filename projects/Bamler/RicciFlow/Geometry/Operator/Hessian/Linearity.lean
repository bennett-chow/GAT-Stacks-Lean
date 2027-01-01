/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! # Linearity and sum bounds for intrinsic scalar Hessians -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Additivity of the actual scalar Hessian, via the Levi-Civita derivative. -/
theorem hessFun_add
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => f y + h y) x v w = hessFun g f x v w + hessFun g h x v w := by
  have hgrad : (fun y => gradFun g (fun z => f z + h z) y) =
      (fun y => gradFun g f y) + (fun y => gradFun g h y) := by
    funext y
    exact gradientFun_add g (hf.mdifferentiableAt (by norm_num))
      (hh.mdifferentiableAt (by norm_num))
  have hsum : ContMDiff I 𝓘(ℝ) ∞ (fun y => f y + h y) := hf.add hh
  have hcov : (LeviCivita g)
      ((fun y => gradFun g f y) + (fun y => gradFun g h y)) x =
      (LeviCivita g) (fun y => gradFun g f y) x +
        (LeviCivita g) (fun y => gradFun g h y) x :=
    (LeviCivita g).isCovariantDerivativeOnUniv.add
      (gradientFun_mdiffAt g hf x) (gradientFun_mdiffAt g hh x)
  rw [hessFun_eq_cov_grad g hsum, hessFun_eq_cov_grad g hf,
    hessFun_eq_cov_grad g hh, hgrad, hcov]
  simp only [add_apply, map_add]

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The canonical covariant Hessian tensor preserves sums of smooth scalars. -/
theorem hessTensorAt_add
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    hessTensorAt g (fun y => f y + h y) x = hessTensorAt g f x + hessTensorAt g h x := by
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hV]
  simp only [add_apply, hessTensorAt_apply, hessFun_add g hf hh]

omit [I.Boundaryless] [T2Space M] in
/-- Negation commutes with the canonical Hessian tensor even for a scalar
without a regularity hypothesis. -/
theorem hessTensorAt_neg (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    hessTensorAt g (fun y => -f y) x = -hessTensorAt g f x := by
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hV]
  simp only [neg_apply, hessTensorAt_apply]
  have he := congrArg (fun F => F x (V 0) (V 1)) (hessFun_smul g (-1) f)
  simpa only [neg_one_smul, Pi.neg_def, LinearMap.neg_apply] using he

/-- The canonical covariant Hessian tensor preserves differences of smooth scalars. -/
theorem hessTensorAt_sub
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    hessTensorAt g (fun y => f y - h y) x = hessTensorAt g f x - hessTensorAt g h x := by
  have hneg : ContMDiff I 𝓘(ℝ) ∞ (fun y => -h y) := hh.neg
  change hessTensorAt g (fun y => f y + -h y) x =
    hessTensorAt g f x + -hessTensorAt g h x
  rw [hessTensorAt_add g hf hneg, hessTensorAt_neg]

/-- The squared Hessian norm of a sum is controlled by the two original energies. -/
theorem normSq_hessTensorAt_add_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    normSq0S g x 2 (hessTensorAt g (fun y => f y + h y) x) ≤
      2 * normSq0S g x 2 (hessTensorAt g f x) +
        2 * normSq0S g x 2 (hessTensorAt g h x) := by
  rw [hessTensorAt_add g hf hh]
  exact normSq0S_add_le g x 2 _ _

/-- The same energy bound applies to a difference. -/
theorem normSq_hessTensorAt_sub_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    normSq0S g x 2 (hessTensorAt g (fun y => f y - h y) x) ≤
      2 * normSq0S g x 2 (hessTensorAt g f x) +
        2 * normSq0S g x 2 (hessTensorAt g h x) := by
  rw [hessTensorAt_sub g hf hh]
  exact normSq0S_sub_le g x 2 _ _

end DifferentialGeometry.Geometry.Connection
