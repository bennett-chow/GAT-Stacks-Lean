import IndexTheory.Algebra.CurvatureTensor4
import Mathlib.Algebra.Order.Chebyshev

/-!
# Four-dimensional algebraic curvature contraction bounds

These estimates concern the actual metric curvature. They supply the algebraic
part of absolute Euler integrability; they do not assert an ALE decay estimate.
-/

namespace IndexTheory.CurvatureCoordinates4

open scoped BigOperators

/-- The Ricci contraction is bounded by four times the full tensor norm squared. -/
theorem ricciNormSq_le_four_fullTensorNormSq (c : Coefficients) :
    ricciNormSq c ≤ 4 * fullTensorNormSq c := by
  rw [ricciNormSq_eq_tensor_contraction, fullTensorNormSq_eq_tensor_sum]
  have hsum : (∑ j : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
      tensor c i j k l ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        tensor c i j k l ^ 2 := by
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4,
          tensor c i j k l ^ 2 := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4,
          tensor c i j k l ^ 2 := Finset.sum_comm
      _ = _ := by
        exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← hsum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro l _
  calc
    _ ≤ 4 * ∑ i : Fin 4, tensor c i j i l ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun i : Fin 4 => tensor c i j i l)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ => sq_nonneg (tensor c i j k l))
          (Finset.mem_univ i)) (by norm_num)

/-- The scalar trace is bounded by four times the Ricci tensor norm squared. -/
theorem scalar_sq_le_four_ricciNormSq (c : Coefficients) :
    scalar c ^ 2 ≤ 4 * ricciNormSq c := by
  rw [scalar_eq_tensor_contraction, ricciNormSq_eq_tensor_contraction]
  calc
    _ ≤ 4 * ∑ j : Fin 4, (∑ i : Fin 4, tensor c i j i j) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun j : Fin 4 => ∑ i : Fin 4, tensor c i j i j)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (fun l _ => sq_nonneg (∑ i : Fin 4, tensor c i j i l))
          (Finset.mem_univ j)

end IndexTheory.CurvatureCoordinates4
