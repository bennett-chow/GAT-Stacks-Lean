import IndexTheory.Donaldson.Reduction

/-! # Convention checks that rule out plausible but incorrect formulations -/
namespace IndexTheory.Donaldson

/-- Gram matrix [[2,1],[1,1]], a nonorthonormal integral basis for Z². -/
def nonorthonormalForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  LinearMap.mk₂ ℤ
    (fun x y => 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + x 1 * y 1)
    (by intros; simp; ring)
    (by intros; simp; ring)
    (by intros; simp; ring)
    (by intros; simp; ring)

/-- The diagonal entries modulo two are NOT the coordinates of a
characteristic vector in an arbitrary integral basis. -/
theorem diagonal_parity_is_not_characteristic :
    ¬ IsCharacteristic nonorthonormalForm ![0, 1] := by
  intro h
  have hx := h ![1, 0]
  norm_num [nonorthonormalForm, LinearMap.mk₂_apply] at hx

/-- The correct coordinates in this basis are (1,0): S c ≡ diag(S) mod 2. -/
theorem corrected_vector_is_characteristic :
    IsCharacteristic nonorthonormalForm ![1, 0] := by
  intro x
  change 2 ∣ (2 * 1 * x 0 + 1 * x 1 + 0 * x 0 + 0 * x 1) -
    (2 * x 0 * x 0 + x 0 * x 1 + x 1 * x 0 + x 1 * x 1)
  have h : 2 ∣ x 1 * (x 1 - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self (x 1))
  obtain ⟨k, hk⟩ := h
  refine ⟨x 0 - x 0 * x 0 - x 0 * x 1 - k, ?_⟩
  nlinarith

/-- The one-point boundary case is included by the same dimension convention. -/
theorem complex_index_one_dimensions : 2 * (1 : ℤ) - 1 = 1 ∧ (1 : ℕ) - 1 = 0 := by
  norm_num

end IndexTheory.Donaldson
