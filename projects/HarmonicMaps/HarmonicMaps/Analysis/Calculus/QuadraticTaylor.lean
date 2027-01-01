/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic Taylor control on a convex domain

The first
statement uses a Lipschitz derivative; the second derives that input from the
actual second derivative bound. No sharp one-half coefficient is asserted.
-/

open Set
open scoped NNReal
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Lipschitz derivative controls the first-order Taylor remainder on a
convex set, with no completeness or finite-dimensionality assumptions. -/
theorem LipschitzOnWith.norm_sub_sub_fderiv_le
    {f : E → F} {s : Set E} {M : ℝ≥0}
    (hD : LipschitzOnWith M (fderiv ℝ f) s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) (hs : Convex ℝ s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (M : ℝ) * ‖y - x‖ ^ 2 := by
  have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hb (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (M : ℝ) * ‖y - x‖ := by
    have hh : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (M : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using hD.dist_le_mul z (hseg hz) x hx
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) M.coe_nonneg)
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf z (hseg hz)) hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [pow_two, mul_assoc] using hh

/-- A uniform actual Hessian bound gives the quadratic Taylor estimate on an
open convex set. The derivative-Lipschitz bound is derived, not supplied. -/
theorem ContDiffOn.norm_sub_sub_fderiv_le_of_second_derivative_bound
    {f : E → F} {s : Set E} {M : ℝ≥0}
    (hf : ContDiffOn ℝ 2 f s) (hso : IsOpen s) (hs : Convex ℝ s)
    (hM : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (M : ℝ) * ‖y - x‖ ^ 2 := by
  have hdiff (z : E) (hz : z ∈ s) : DifferentiableAt ℝ f z :=
    ((hf z hz).contDiffAt (hso.mem_nhds hz)).differentiableAt (by norm_num)
  have hDcont : ContDiffOn ℝ 1 (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hso (by norm_num)
  have hDdiff (z : E) (hz : z ∈ s) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hDcont z hz).contDiffAt (hso.mem_nhds hz)).differentiableAt (by norm_num)
  have hD : LipschitzOnWith M (fderiv ℝ f) s :=
    hs.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz => (hDdiff z hz).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by exact_mod_cast hM z hz)
  exact hD.norm_sub_sub_fderiv_le hdiff hs hx hy
