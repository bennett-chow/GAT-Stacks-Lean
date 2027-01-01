/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness from an actual smooth equation for the full differential -/

noncomputable section
open Set
open scoped ContDiff
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A differentiable map whose actual full derivative is a smooth function of
the point and its value is smooth. This is an ordinary regularity bootstrap,
with no assumption about derivatives of the map beyond differentiability. -/
theorem contDiffOn_of_fderiv_eq_smooth
    {U : Set P} (hU : IsOpen U) {V : Set Q} {f : P → Q}
    (hf : DifferentiableOn ℝ f U) (hmap : MapsTo f U V)
    (F : P × Q → P →L[ℝ] Q) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    (heq : ∀ x ∈ U, fderiv ℝ f x = F (x, f x)) : ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    refine ⟨hf, by simp, ?_⟩
    exact ((contDiffOn_infty.mp hF n).comp (contDiffOn_id.prodMk ih)
      (fun x hx => ⟨hx, hmap hx⟩)).congr heq
