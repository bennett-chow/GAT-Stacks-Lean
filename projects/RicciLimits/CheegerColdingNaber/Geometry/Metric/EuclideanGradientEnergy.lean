/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The actual Euclidean Riemannian gradient energy equals the squared derivative norm. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Identification with the canonical Euclidean derivative norm, without any
smoothness hypothesis or replacement of the actual Riemannian gradient. -/
theorem normGradSq_euclidean_eq_norm_fderiv_sq (f : E → ℝ) (x : E) :
    normGradSqFun (euclideanMetric (E := E)) f x = ‖fderiv ℝ f x‖ ^ 2 := by
  let v : E := gradFun (euclideanMetric (E := E)) f x
  have he : InnerProductSpace.toDualMap ℝ E v = fderiv ℝ f x := by
    ext w
    change inner ℝ v w = fderiv ℝ f x w
    have hh := inner_gradFun (euclideanMetric (E := E)) f x w
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hn := congrArg norm he
  rw [(InnerProductSpace.toDualMap ℝ E).norm_map] at hn
  change inner ℝ v v = ‖fderiv ℝ f x‖ ^ 2
  rw [real_inner_self_eq_norm_sq, hn]
end DifferentialGeometry
