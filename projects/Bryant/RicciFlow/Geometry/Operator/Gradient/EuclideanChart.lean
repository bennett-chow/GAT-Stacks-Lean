/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Euclidean chart gradient controlled by the intrinsic metric -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Euclidean operator norm of the chart gradient transforms using only an
upper bound for the pulled-back metric. The scalar function can agree with the
pullback on just a neighborhood of the point. -/
theorem fderiv_sq_le_chart_normGradSq (g : SmoothRiemannianMetric I M)
    (e : E → M) (f : M → ℝ) (u : E → ℝ) {x : E} (hu : u =ᶠ[𝓝 x] f ∘ e)
    (he : MDifferentiableAt 𝓘(ℝ, E) I e x) (hf : MDifferentiableAt I 𝓘(ℝ) f (e x))
    {A : ℝ} (hA : 0 ≤ A)
    (hcomp : ∀ v : E, g.inner (e x) (mfderiv 𝓘(ℝ, E) I e x v)
      (mfderiv 𝓘(ℝ, E) I e x v) ≤ A * ‖v‖ ^ 2) :
    ‖fderiv ℝ u x‖ ^ 2 ≤ A * normGradSqFun g f (e x) := by
  let S := normGradSqFun g f (e x)
  have hS : 0 ≤ S := normGradSqFun_nonneg _ _ _
  let C := Real.sqrt S * Real.sqrt A
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hd : ∀ v, (fderiv ℝ u x) v =
      g.inner (e x) (gradFun g f (e x)) (mfderiv 𝓘(ℝ, E) I e x v) := by
    intro v
    rw [hu.fderiv_eq, inner_gradFun]
    have h := mfderiv_comp_apply x hf he (show TangentSpace 𝓘(ℝ, E) x from v)
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hN : ‖fderiv ℝ u x‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    rw [hd, Real.norm_eq_abs]
    have hi := Riemannian.abs_inner_le_sqrt_mul_sqrt g (e x) (gradFun g f (e x))
      (mfderiv 𝓘(ℝ, E) I e x v)
    refine hi.trans ?_
    have hv := Real.sqrt_le_sqrt (hcomp v)
    rw [Real.sqrt_mul hA, Real.sqrt_sq (norm_nonneg v)] at hv
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg S)).trans_eq (mul_assoc _ _ _).symm
  have hs := (sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ u x)]) hN)
  simpa only [C, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hA, mul_comm S] using hs
end DifferentialGeometry.Geometry.Operator
