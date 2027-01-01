/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat

/-!
# Third turns and the largest odd order: the arithmetic of the examples

Source: DG Stacks, *Nilpotent structures · The largest odd order in a rational linear group*
(`riemannian-geometry/collapsing-geometry/nilpotent-structures/linear-odd.html`, `#examples`,
`#permutations`).

The page proposes `l(d) = 3^a o(a)`, `a = ⌊d/2⌋`, for the largest odd order of a finite subgroup
of `GL_d(ℚ)`, with `o(a)` the largest odd order in `S_a`, and Dixon's bound
`l(d) ≤ 3^{(3a-1)/2}`. We check the arithmetic and matrix facts behind its examples:

* `thirdTurn_pow_three`, `orderOf_thirdTurn`: the page's integer third turn
  `T = [[0, -1], [1, -1]]` has `T³ = 1` and order exactly `3`; `det_thirdTurn`: `det T = 1`.
* `thirdTurn_no_fixed` (a supporting fact, not stated on the page): `T` fixes no nonzero
  rational vector.
* `tower_closed_form`: the recurrence the page gives for the orders of its tower ("three copies
  with independent actions, cyclically permuted"), `v₀ = 1`, `v_{j+1} = 3 v_j³`, has solution
  `v_j = 3^{(3^j - 1)/2}`, equal to the closed form Alspach–Berggren give for `o(3^j)` (`o` is not
  formalized here).
* `dixon_equality`: for `a = 3^j`, `3^a · 3^{(a-1)/2} = 3^{(3a-1)/2}`; so, granted the group
  orders, the examples would attain Dixon's bound.

Not proved here: that these constructions are groups of the stated orders, the maximality
`l(d) = 3^a o(a)`, and Dixon's bound itself.
-/

namespace RicciFlow.Geometry.Collapsing.OddThirdTurns

/-- The third turn `T = [[0, -1], [1, -1]]`. -/
def thirdTurn : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

/-- `T³ = 1`. -/
theorem thirdTurn_pow_three :
    RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn ^ 3 = 1 := by
  unfold RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `T` has order exactly `3`. -/
theorem orderOf_thirdTurn :
    orderOf RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn = 3 := by
  apply orderOf_eq_prime thirdTurn_pow_three
  unfold RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- `det T = 1`. -/
theorem det_thirdTurn :
    RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn.det = 1 := by
  unfold RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn
  simp [Matrix.det_fin_two]

/-- `T` fixes no nonzero rational vector. -/
theorem thirdTurn_no_fixed :
    ∀ v : Fin 2 → ℚ,
      (RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn.map
          (Int.cast : ℤ → ℚ)).mulVec v = v →
        v = 0 := by
  intro v hv
  unfold RicciFlow.Geometry.Collapsing.OddThirdTurns.thirdTurn at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i <;> simp <;> linarith

/-- The tower `v₀ = 1`, `v_{j+1} = 3 v_j³` is `v_j = 3^{(3^j - 1)/2}`. -/
theorem tower_closed_form :
    ∀ v : ℕ → ℕ, v 0 = 1 → (∀ j, v (j + 1) = 3 * v j ^ 3) →
      ∀ j, v j = 3 ^ ((3 ^ j - 1) / 2) := by
  intro v h0 hs j
  induction j with
  | zero => simp [h0]
  | succ n ih =>
    have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hodd : Odd (3 ^ n) := Odd.pow (by decide)
    have he : (3 ^ (n + 1) - 1) / 2 = 3 * ((3 ^ n - 1) / 2) + 1 := by
      rw [pow_succ]
      obtain ⟨k, hk⟩ := hodd
      omega
    rw [hs, ih, he]
    ring

/-- For `a = 3^j`, `3^a · 3^{(a-1)/2} = 3^{(3a-1)/2}`. -/
theorem dixon_equality :
    ∀ j : ℕ, 3 ^ (3 ^ j) * 3 ^ ((3 ^ j - 1) / 2) = 3 ^ ((3 * 3 ^ j - 1) / 2) := by
  intro j
  rw [← pow_add]
  congr 1
  have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have : Odd (3 ^ j) := Odd.pow (by decide)
  omega

end RicciFlow.Geometry.Collapsing.OddThirdTurns
