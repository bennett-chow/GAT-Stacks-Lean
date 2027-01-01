import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! # Algebraic cancellation of a grading trace

These are identities for the algebraic trace. The signature application uses
them on finite-dimensional positive eigenspaces, never as an operator trace on
an infinite-dimensional L² space.
-/
noncomputable section
namespace LinearMap
variable {𝕜 V : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] [AddCommGroup V] [Module 𝕜 V]

/-- An involution anticommuting with an endomorphism forces its trace to vanish. -/
theorem trace_eq_zero_of_anticommute_of_involution (S J : Module.End 𝕜 V)
    (hJ : J * J = 1) (hSJ : J * S = -(S * J)) : trace 𝕜 V S = 0 := by
  have he : J * S * J = -S := by
    rw [hSJ, neg_mul, mul_assoc, hJ, mul_one]
  have ht := trace_mul_cycle 𝕜 J S J
  rw [he, hJ, one_mul, map_neg] at ht
  have h2 : (2 : 𝕜) * trace 𝕜 V S = 0 := by linear_combination -ht
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : 𝕜))

/-- Exact/coexact-type algebra produces the cancelling involution: complementary
annihilating operators add to a nonzero scalar, while the grading exchanges them.
No involution or trace conclusion is assumed as input. -/
theorem trace_eq_zero_of_exchange_complementary (S A B : Module.End 𝕜 V)
    (μ : 𝕜) (hμ : μ ≠ 0) (hAB : A * B = 0)
    (hsum : A + B = μ • (1 : Module.End 𝕜 V))
    (hSA : S * A = B * S) : trace 𝕜 V S = 0 := by
  have hBA : B * A = 0 := by
    calc
      B * A = (A + B) * A - A * (A + B) := by noncomm_ring [hAB]
      _ = 0 := by
        rw [hsum, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  have hSB : S * B = A * S := by
    calc
      S * B = S * (A + B) - S * A := by noncomm_ring
      _ = (A + B) * S - B * S := by
        rw [hsum, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hSA]
      _ = A * S := by noncomm_ring
  let J : Module.End 𝕜 V := μ⁻¹ • (A - B)
  apply trace_eq_zero_of_anticommute_of_involution S J
  · have hsq : (A - B) * (A - B) = (A + B) * (A + B) := by
      noncomm_ring [hAB, hBA]
    dsimp only [J]
    rw [smul_mul_smul_comm, hsq, hsum, smul_mul_smul_comm, one_mul,
      smul_smul]
    simp [hμ, mul_left_comm]
  · have hex : (A - B) * S = -(S * (A - B)) := by
      rw [sub_mul, mul_sub, hSA, hSB]
      abel
    dsimp only [J]
    rw [smul_mul_assoc, hex, smul_neg, mul_smul_comm]

end LinearMap
end
