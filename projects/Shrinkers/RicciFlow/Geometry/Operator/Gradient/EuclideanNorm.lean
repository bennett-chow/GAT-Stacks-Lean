/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorCoordinates
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The intrinsic Euclidean gradient norm equals the actual derivative norm -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Intrinsic Euclidean gradient square equals the squared dual norm of the
actual Frechet derivative. This also respects the canonical totalized derivatives. -/
theorem normGradSqFun_euclidean_eq_fderiv_sq (f : E → ℝ) (x : E) :
    normGradSqFun (euclideanMetric (E := E)) f x = ‖fderiv ℝ f x‖ ^ 2 := by
  classical
  let B := stdOrthonormalBasis ℝ E
  let e := euclideanMetric (E := E)
  let B₀ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) := B.toBasis
  have hB : ∀ i j, e.inner x (B₀ i) (B₀ j) = if i = j then 1 else 0 :=
    fun i j => B.inner_eq_ite i j
  rw [normGradSqFun_def, inner_self_eq_sum_sq_of_orthonormal e B₀ hB, B.norm_dual]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradFun_metricDual_mvfderiv, mvfderiv_eq_fderiv]
  rfl
end DifferentialGeometry.Geometry.Operator
