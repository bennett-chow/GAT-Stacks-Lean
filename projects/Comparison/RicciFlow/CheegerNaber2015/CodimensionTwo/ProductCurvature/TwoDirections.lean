import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The independent components of a curvature tensor with only two transverse directions. -/
open scoped BigOperators
namespace DifferentialGeometry.Geometry.Curvature

/-- Pair symmetry, alternation, vanishing on horizontal slots, and a vanishing Ricci trace
force all curvature components to vanish when just two transverse directions remain. -/
theorem components_eq_zero_of_codimension_two_curvature_nullity
    {H : Type*} [Fintype H]
    (A : H ⊕ Fin 2 → H ⊕ Fin 2 → H ⊕ Fin 2 → H ⊕ Fin 2 → ℝ)
    (h12 : ∀ i j k l, A i j k l = -A j i k l)
    (h34 : ∀ i j k l, A i j k l = -A i j l k)
    (hpair : ∀ i j k l, A i j k l = A k l i j)
    (hnull : ∀ i j k l, A i j (.inl k) l = 0)
    (htrace : ∀ j, ∑ i, A i j j i = 0) :
    ∀ i j k l, A i j k l = 0 := by
  have h₁ (i : H) (j k l) : A (.inl i) j k l = 0 := by rw [hpair, hnull]
  have h₂ (i) (j : H) (k l) : A i (.inl j) k l = 0 := by rw [h12, h₁, neg_zero]
  have h₄ (i j k) (l : H) : A i j k (.inl l) = 0 := by rw [h34, hnull, neg_zero]
  have hd₁ (i j k) : A i i j k = 0 := by linarith [h12 i i j k]
  have hd₂ (i j k) : A i j k k = 0 := by linarith [h34 i j k k]
  let a : H ⊕ Fin 2 := .inr 0
  let b : H ⊕ Fin 2 := .inr 1
  have hba : A b a a b = 0 := by
    have h := htrace a
    rw [Fintype.sum_sum_type] at h
    simpa only [h₁, Finset.sum_const_zero, zero_add, Fin.sum_univ_two, a, b, hd₁] using h
  have hab : A a b a b = 0 := by rw [h12, hba, neg_zero]
  have hab' : A a b b a = 0 := by rw [h34, hab, neg_zero]
  have hba' : A b a b a = 0 := by rw [h12, hab', neg_zero]
  rintro (i | i) j k l
  · exact h₁ i j k l
  rcases j with j | j
  · exact h₂ _ j k l
  rcases k with k | k
  · exact hnull _ _ k l
  rcases l with l | l
  · exact h₄ _ _ _ l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | apply hd₁ | apply hd₂ | exact hab | exact hab' | exact hba | exact hba'

end DifferentialGeometry.Geometry.Curvature
