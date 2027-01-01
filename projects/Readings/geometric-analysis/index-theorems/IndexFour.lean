/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.QuadraticContraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-! # Curvature contractions and the signature defect in dimension four

The four slots of the curvature array are in the order ⟨R(i,j)k,l⟩.
In the energy comparison both integrals are divided by 4π².
-/

namespace RicciFlow.Geometry.IndexFour

open DifferentialGeometry.PDE.RicciFlow Real

/-- The mixed component of the double Hodge star differs from the original
component by the off-diagonal Ricci contraction. -/
theorem mixed_complement {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : Rm04PairSymm R) :
    -R 2 3 3 1 = R 0 1 2 0 - ∑ k, R k 1 2 k := by
  have h₁ : R 1 1 2 1 = 0 := by linarith [h.swap12 1 1 2 1]
  have h₂ : R 2 1 2 2 = 0 := by linarith [h.swap34 2 1 2 2]
  simp only [Fin.sum_univ_succ]
  change -R 2 3 3 1 = R 0 1 2 0 - (R 0 1 2 0 + (R 1 1 2 1 +
    (R 2 1 2 2 + (R 3 1 2 3 + 0))))
  rw [h.pair 2 3 3 1, h₁, h₂]
  ring

/-- The ratio of the difference of rotation traces to the displacement
determinant. The arguments are the two half-angles in the oriented end. -/
theorem rotation_quotient {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) :
    (2 * cos (2 * a - 2 * b) - 2 * cos (2 * a + 2 * b)) /
      ((2 - 2 * cos (2 * a)) * (2 - 2 * cos (2 * b))) =
      cos a / sin a * (cos b / sin b) := by
  rw [cos_sub, cos_add, cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub,
    sin_two_mul, sin_two_mul]
  have scale (x : ℝ) : 2 - 2 * (1 - 2 * sin x ^ 2) = 4 * sin x ^ 2 := by ring
  rw [scale, scale]
  field_simp
  ring

/-- The exact slack in the ALE inequality is twice the smaller
normalized energy. The two geometric integral identities are hypotheses. -/
theorem signature_slack {A B e s : ℝ} (sum : A + B = 2 * e) (diff : A - B = 3 * s) :
    2 * e - 3 * |s| = 2 * min A B := by
  rcases le_total A B with h | h
  · rw [min_eq_left h, abs_of_nonpos (show s ≤ 0 by linarith)]
    linarith
  · rw [min_eq_right h, abs_of_nonneg (show 0 ≤ s by linarith)]
    linarith

/-- The sharp comparison and its equality case for nonnegative energies. -/
theorem signature_bound {A B e s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (sum : A + B = 2 * e) (diff : A - B = 3 * s) :
    3 * |s| ≤ 2 * e ∧ (3 * |s| = 2 * e ↔ A = 0 ∨ B = 0) := by
  have h := signature_slack sum diff
  rcases le_total A B with hab | hab
  · rw [min_eq_left hab] at h
    exact ⟨by linarith, fun he => Or.inl (by linarith), by rintro (ha | hb) <;> linarith⟩
  · rw [min_eq_right hab] at h
    exact ⟨by linarith, fun he => Or.inr (by linarith), by rintro (ha | hb) <;> linarith⟩

end RicciFlow.Geometry.IndexFour

#check @RicciFlow.Geometry.IndexFour.mixed_complement
#print axioms RicciFlow.Geometry.IndexFour.mixed_complement

#check @RicciFlow.Geometry.IndexFour.rotation_quotient
#print axioms RicciFlow.Geometry.IndexFour.rotation_quotient

#check @RicciFlow.Geometry.IndexFour.signature_slack
#print axioms RicciFlow.Geometry.IndexFour.signature_slack

#check @RicciFlow.Geometry.IndexFour.signature_bound
#print axioms RicciFlow.Geometry.IndexFour.signature_bound
