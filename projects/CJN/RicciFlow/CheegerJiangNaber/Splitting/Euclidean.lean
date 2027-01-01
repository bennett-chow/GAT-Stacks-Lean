/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerNaber2015.Splitting.Euclidean
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Exact orthonormal Euclidean coordinates satisfy the CJN splitting definition
in every rank and at every positive tolerance. This checks the joint norm and
the total Hessian convention on the standard model.
-/

noncomputable section
open Manifold WithLp
open scoped Manifold ContDiff InnerProductSpace

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Orthonormal Euclidean coordinates are harmonic splitting maps with arbitrary
positive accuracy on every positive-radius ball. -/
theorem isHarmonicSplittingOnBall_euclidean_orthonormal
    {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (p : E)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    IsHarmonicSplittingOnBall euclideanMetric (fun a => inner ℝ (v a)) p r ε := by
  let b : ℝ := k + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let η := ε / b
  have hη : 0 < η := div_pos hε hb
  have hηb : η * b = ε := div_mul_cancel₀ ε hb.ne'
  have hηε : η ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left hb1 hη.le]
  apply harmonicSplitting_of_component
    (isComponentSplittingOnBall_euclidean_orthonormal hv p hr hη) hηε
  · have hgap : (k : ℝ) < b ^ 2 := by dsimp [b]; nlinarith [sq_nonneg (k : ℝ)]
    have hh := mul_lt_mul_of_pos_right hgap (sq_pos_of_pos hη)
    nlinarith only [hh, sq_nonneg (η * b - ε), congrArg (fun t : ℝ => t ^ 2) hηb]
  · intro x _ w
    change E at w
    have hd (a : Fin k) : mvfderiv 𝓘(ℝ, E) (inner ℝ (v a)) x w = ⟪v a, w⟫_ℝ := by
      have hh := inner_gradFun euclideanMetric (inner ℝ (v a)) x w
      rw [gradient_inner_euclideanMetric] at hh
      exact hh.symm
    simp_rw [hd]
    have hs := hv.sum_inner_products_le (s := Finset.univ) w
    have hn : ‖toLp 2 (fun a => ⟪v a, w⟫_ℝ)‖ ≤ ‖w‖ := by
      rw [EuclideanSpace.norm_eq]
      apply (Real.sqrt_le_iff).2
      refine ⟨norm_nonneg _, ?_⟩
      simpa only [RCLike.normSq_to_real, real_inner_comm, sq_abs] using hs
    change ‖toLp 2 (fun a => ⟪v a, w⟫_ℝ)‖ ≤ (1 + ε) * Real.sqrt ⟪w, w⟫_ℝ
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact hn.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))

end CheegerJiangNaber
