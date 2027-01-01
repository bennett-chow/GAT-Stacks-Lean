import AlternatingDerivative

/-! Pairing the differentiation direction with the vector slot it differentiates. -/
noncomputable section
open Equiv Equiv.Perm
namespace IndexTheory.EvenRank
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the skew part of a derivative survives in a slot.
The vector in slot zero stays fixed. -/
theorem alt_slot [NeZero d] (A : ContinuousMultilinearMap ℝ (fun _ : Fin d => E) ℝ)
    (W : Perm (Fin d) → Fin d → E) (j : Fin d) (hj : j ≠ 0)
    (h : ∀ τ i, i ≠ j → W (τ * swap (0 : Fin d) j) i = W τ i)
    (F : Perm (Fin d) → E) :
    2 * (∑ τ, sign τ • A (Function.update (W τ) j (F τ))) =
    ∑ τ, sign τ • A (Function.update (W τ) j (F τ - F (τ * swap 0 j))) := by
  let P := swap 0 j
  let f := fun τ => sign τ • A (Function.update (W τ) j (F τ))
  have he := Equiv.sum_comp (Equiv.mulRight P) f
  change ∑ τ, f (τ * P) = ∑ τ, f τ at he
  change 2 * ∑ τ, f τ = _
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  have hw : Function.update (W (τ * P)) j (F (τ*P)) =
      Function.update (W τ) j (F (τ*P)) := by
    funext i
    by_cases hi : i = j
    · simp [hi]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, h τ i hi]
  have hp : sign P = -1 := sign_swap hj.symm
  simp only [f, hw, map_mul, hp, mul_neg, mul_one, A.map_update_sub, smul_sub]
  rcases Int.units_eq_one_or (sign τ) with e|e <;> simp [e,P,sub_eq_add_neg]
end IndexTheory.EvenRank
