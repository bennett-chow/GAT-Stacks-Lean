import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Finite spectral cancellation shared by signature and Dirac operators

These results apply to finite-dimensional eigenspaces after their invariance and
operator identities have been proved. They do not define an infinite-dimensional
heat trace, construct an eigenspace, or assert a local index theorem.
-/

namespace IndexTheory.Index

noncomputable section

variable {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- A grading has zero trace when it anticommutes with an involution.
The finite-dimensional hypothesis is intentional: this is an eigenspace lemma,
not cyclicity of an unbounded operator trace. -/
theorem trace_eq_zero_of_anticommuting_involution
    (T J : Module.End 𝕜 V) (hJ : J * J = 1) (hanti : J * T = -(T * J)) :
    LinearMap.trace 𝕜 V T = 0 := by
  have hconj : J * T * J = -T := by
    rw [hanti, neg_mul, mul_assoc, hJ, mul_one]
  let b := Module.finBasis 𝕜 V
  have hcycle : LinearMap.trace 𝕜 V (J * T * J) = LinearMap.trace 𝕜 V T := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b, LinearMap.toMatrix_mul,
      Matrix.trace_mul_comm, ← LinearMap.toMatrix_mul, ← mul_assoc, hJ, one_mul,
      LinearMap.trace_eq_matrix_trace 𝕜 b]
  have htrace : LinearMap.trace 𝕜 V T = -LinearMap.trace 𝕜 V T := by
    calc
      LinearMap.trace 𝕜 V T = LinearMap.trace 𝕜 V (J * T * J) := hcycle.symm
      _ = -LinearMap.trace 𝕜 V T := by rw [hconj, map_neg]
  have htwo : (2 : 𝕜) * LinearMap.trace 𝕜 V T = 0 := by
    linear_combination htrace
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

omit [CharZero 𝕜] [FiniteDimensional 𝕜 V] in
/-- The difference of complementary orthogonal algebraic projections squares
to one. In the signature application these are `λ⁻¹dδ` and `λ⁻¹δd` on a
positive eigenspace, once those actual operators have been constructed. -/
theorem sub_sq_eq_one_of_complementary_projections
    (E F : Module.End 𝕜 V) (hE : E * E = E) (hF : F * F = F)
    (hEF : E * F = 0) (hFE : F * E = 0) (hsum : E + F = 1) :
    (E - F) * (E - F) = 1 := by
  calc
    (E - F) * (E - F) = E * E - E * F - F * E + F * F := by noncomm_ring
    _ = 1 := by rw [hE, hF, hEF, hFE, sub_zero, sub_zero, hsum]

/-- Exchanging exact and coexact summands forces the middle-degree star trace
to vanish on a positive eigenspace. All operator identities are explicit. -/
theorem trace_eq_zero_of_exchanged_projections
    (T E F : Module.End 𝕜 V) (hE : E * E = E) (hF : F * F = F)
    (hEF : E * F = 0) (hFE : F * E = 0) (hsum : E + F = 1)
    (hET : E * T = T * F) (hFT : F * T = T * E) :
    LinearMap.trace 𝕜 V T = 0 := by
  apply trace_eq_zero_of_anticommuting_involution T (E - F)
    (sub_sq_eq_one_of_complementary_projections E F hE hF hEF hFE hsum)
  rw [sub_mul, hET, hFT, mul_sub, neg_sub]

/-- Dirac cancellation on a nonzero eigenspace of its square. In applications
`T` is chirality and `D` is the restriction of the actual Dirac operator. -/
theorem trace_eq_zero_of_anticommuting_square
    (T D : Module.End 𝕜 V) (mu : 𝕜) (hmu : mu ≠ 0)
    (hD : D * D = mu • (1 : Module.End 𝕜 V)) (hanti : D * T = -(T * D)) :
    LinearMap.trace 𝕜 V T = 0 := by
  have hconj : D * T * D = -(mu • T) := by
    rw [hanti, neg_mul, mul_assoc, hD, mul_smul_comm, mul_one]
  let b := Module.finBasis 𝕜 V
  have hcycle : LinearMap.trace 𝕜 V (D * T * D) = mu * LinearMap.trace 𝕜 V T := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b, LinearMap.toMatrix_mul,
      Matrix.trace_mul_comm, ← LinearMap.toMatrix_mul, ← mul_assoc, hD,
      smul_mul_assoc, one_mul, ← LinearMap.trace_eq_matrix_trace 𝕜 b,
      map_smul, smul_eq_mul]
  rw [hconj, map_neg, map_smul, smul_eq_mul] at hcycle
  have htwo : (2 : 𝕜) * (mu * LinearMap.trace 𝕜 V T) = 0 := by
    linear_combination -hcycle
  exact (mul_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left (by norm_num))).resolve_left hmu

end
end IndexTheory.Index
