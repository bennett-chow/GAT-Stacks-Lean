import Mathlib.Basic.Real.Basic

/-! Elementary composition of a lower graph estimate with a stronger-domain
upper bound. All constants are chosen before the input. -/
namespace Smoothability.DiracH2CutoffJets

/-- A graph-controlled quantity is bounded by the stronger domain norm when
both the original input norm and the image norm are controlled there. -/
theorem exists_bound_of_lower_and_image {S : Type*}
    (Q H N D : S → ℝ)
    (hQ : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, Q x ≤ A * (H x + D x))
    (hH : ∀ x, H x ≤ N x)
    (hD : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, D x ≤ K * N x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Q x ≤ C * N x := by
  obtain ⟨A, hA, hQ⟩ := hQ
  obtain ⟨K, hK, hD⟩ := hD
  refine ⟨A * (1 + K), mul_nonneg hA (add_nonneg zero_le_one hK), ?_⟩
  intro x
  calc
    Q x ≤ A * (H x + D x) := hQ x
    _ ≤ A * (N x + K * N x) :=
      mul_le_mul_of_nonneg_left (add_le_add (hH x) (hD x)) hA
    _ = A * ((1 + K) * N x) := by rw [add_mul, one_mul]
    _ = (A * (1 + K)) * N x := (mul_assoc A (1 + K) (N x)).symm

end Smoothability.DiracH2CutoffJets
