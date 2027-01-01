/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # Directional estimates from a weak limit of positive blocks

In real coordinates, testing the Hermitian block on the spatial direction
and last component `-2s` gives a spatial half, a mixed term and four times
the last entry times `s²`. Move the derivative onto the density. There is no
derivative of the limiting function in the input.
-/

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Scalar evaluations of the three blocks on compactly supported probability
densities. The spatial and last blocks can be singular before passage to the
limit. The mixed entry is specified by the original functions `w i`. -/
def HasPositiveBlockLimit (μ : Measure E) (U : Set E) (w : ℕ → E → ℝ) (u : E → ℝ)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (B : ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∀ y, 0 ≤ φ y) → (∫ y, φ y ∂μ) = 1 → ∀ v : E,
    ∃ A D δ : ℕ → ℝ,
      Tendsto A atTop (𝓝 (∫ y, φ y * g y v v ∂μ)) ∧
      Tendsto (fun i => ∫ y, fderiv ℝ φ y v * w i y ∂μ) atTop
        (𝓝 (∫ y, fderiv ℝ φ y v * u y ∂μ)) ∧
      Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ i in atTop, D i ≤ B / 8 + δ i) ∧
      ∀ s : ℝ, ∀ᶠ i in atTop,
        0 ≤ A i / 2 + s * (∫ y, fderiv ℝ φ y v * w i y ∂μ) + 4 * s ^ 2 * D i

variable {μ : Measure E} {U : Set E} {w : ℕ → E → ℝ} {u φ : E → ℝ}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {B : ℝ}

/-- Schur estimate after testing and taking limits. In particular this also
handles zero budget. Neither diagonal convergence nor a strictly positive
lower bound on the last diagonal is required. -/
theorem HasPositiveBlockLimit.integral_sq_le (h : HasPositiveBlockLimit μ U w u g B)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hp : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y ∂μ) = 1) (v : E) :
    (∫ y, fderiv ℝ φ y v * u y ∂μ) ^ 2 ≤ B * ∫ y, φ y * g y v v ∂μ := by
  obtain ⟨A, D, δ, hA, hmix, hδ, last, block⟩ := h φ hφ hc hs hp hi v
  have quad (s : ℝ) : 0 ≤ B * (s * s) + (2 * ∫ y, fderiv ℝ φ y v * u y ∂μ) * s +
      ∫ y, φ y * g y v v ∂μ := by
    have lim := (((hδ.const_add (B / 8)).const_mul (8 * s ^ 2)).add
      (hmix.const_mul (2 * s))).add hA
    have pos : 0 ≤ 8 * s ^ 2 * (B / 8 + 0) +
        2 * s * (∫ y, fderiv ℝ φ y v * u y ∂μ) + ∫ y, φ y * g y v v ∂μ := by
      apply ge_of_tendsto lim
      filter_upwards [last, block s] with i hi' hb
      linarith only [hb, mul_le_mul_of_nonneg_left hi' (sq_nonneg s)]
    linarith only [pos]
  have hdisc := discrim_le_zero quad
  unfold discrim at hdisc
  linarith

omit [MeasurableSpace E] in
/-- Freeze a continuous metric at an orthonormal center, simultaneously for
all test directions. The permissible radius may depend on the excess. -/
theorem exists_ball_metric_upper (hg : Continuous g) (h₀ : ∀ v, g 0 v v ≤ ‖v‖ ^ 2)
    {C : ℝ} (hC : 1 < C) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball (0 : E) r, ∀ v, g y v v ≤ C ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨r, hr, bound⟩ :=
    (Metric.continuousAt_iff (f := g) (a := 0)).mp hg.continuousAt
    (C ^ 2 - 1) (by nlinarith)
  refine ⟨r, hr, ?_⟩
  intro y hy v
  have hnorm : ‖g y - g 0‖ ≤ C ^ 2 - 1 := by
    exact (dist_eq_norm (g y) (g 0)).symm.trans_le (bound hy).le
  have small : (g y - g 0) v v ≤ (C ^ 2 - 1) * ‖v‖ * ‖v‖ := by
    refine (le_abs_self _).trans (((g y - g 0) v).le_opNorm v |>.trans ?_)
    exact mul_le_mul_of_nonneg_right (((g y - g 0).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))) (norm_nonneg v)
  simp only [sub_apply] at small
  linarith [h₀ v]

end MeasureTheory
