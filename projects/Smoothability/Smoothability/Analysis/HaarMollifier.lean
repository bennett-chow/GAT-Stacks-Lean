/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # A normalized compact smooth kernel for the original Haar measure -/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff

namespace Smoothability

/-- Every original finite-dimensional real normed space, including dimension
zero, admits a nonnegative smooth unit-integral kernel compactly supported
inside its original open unit ball, for the supplied additive Haar measure. -/
theorem exists_original_haar_mollifier
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [IsAddHaarMeasure μ] :
    ∃ ρ : F → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Metric.ball (0 : F) 1 ∧ (∀ x, 0 ≤ ρ x) ∧
      (∫ x, ρ x ∂μ) = 1 := by
  let b : ContDiffBump (0 : F) := {
    rIn := 1 / 4
    rOut := 1 / 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }
  refine ⟨b.normed μ, b.contDiff_normed, b.hasCompactSupport_normed, ?_,
    b.nonneg_normed, b.integral_normed⟩
  rw [b.tsupport_normed_eq (μ := μ)]
  exact Metric.closedBall_subset_ball (by norm_num [b])

end Smoothability
