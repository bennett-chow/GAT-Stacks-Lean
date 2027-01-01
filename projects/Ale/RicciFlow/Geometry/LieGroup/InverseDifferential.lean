/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ProductDifferential

/-! # Actual logarithmic derivatives of inversion and quotients -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- A constant map has zero actual logarithmic differential. -/
@[simp] theorem leftTrivializedDifferential_const (g : G) (x : M) :
    leftTrivializedDifferential (I := I) (J := J) (fun _ : M => g) x = 0 := by
  simp [leftTrivializedDifferential, mfderiv_const]

/-- The inverse map has logarithmic differential minus Ad(f) applied to that
of f. This follows from differentiating the actual identity f times f inverse. -/
theorem leftTrivializedDifferential_inv {f : M → G} {x : M}
    (hf : MDifferentiableAt J I f x) :
    leftTrivializedDifferential (I := I) (J := J) (fun y => (f y)⁻¹) x =
      -((adjointContinuous (I := I) (f x)).comp
        (leftTrivializedDifferential (I := I) (J := J) f x)) := by
  have hi : MDifferentiableAt J I (fun y => (f y)⁻¹) x :=
    ((contMDiff_inv (I := I) (n := ∞)).mdifferentiableAt
    (x := f x) (by simp)).comp x hf
  have hm := leftTrivializedDifferential_mul hf hi
  simp only [mul_inv_cancel, leftTrivializedDifferential_const, inv_inv] at hm
  exact eq_neg_of_add_eq_zero_right hm.symm

/-- The right quotient of two maps has logarithmic differential given by the
adjoint of the denominator applied to the difference of logarithmic derivatives. -/
theorem leftTrivializedDifferential_mul_inv {f g : M → G} {x : M}
    (hf : MDifferentiableAt J I f x) (hg : MDifferentiableAt J I g x) :
    leftTrivializedDifferential (I := I) (J := J) (fun y => f y * (g y)⁻¹) x =
      (adjointContinuous (I := I) (g x)).comp
        (leftTrivializedDifferential (I := I) (J := J) f x -
          leftTrivializedDifferential (I := I) (J := J) g x) := by
  have hi : MDifferentiableAt J I (fun y => (g y)⁻¹) x :=
    ((contMDiff_inv (I := I) (n := ∞)).mdifferentiableAt
    (x := g x) (by simp)).comp x hg
  rw [leftTrivializedDifferential_mul hf hi, leftTrivializedDifferential_inv hg,
    inv_inv, ContinuousLinearMap.comp_sub, sub_eq_add_neg]

end LieGroup
