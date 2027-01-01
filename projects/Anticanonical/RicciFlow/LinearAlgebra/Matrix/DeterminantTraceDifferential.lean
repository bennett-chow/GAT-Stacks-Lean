import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Algebraic determinant differential as the determinant times trace. -/

namespace Matrix
open scoped BigOperators
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Jacobi's determinant differential, expressed as a sum of row replacements. -/
theorem sum_det_updateRow_eq_det_mul_trace (P Q : Matrix n n R) (hP : IsUnit P.det) :
    (∑ i, (P.updateRow i (Q i)).det) = P.det * (P⁻¹ * Q).trace := by
  have hQP : (Q * P⁻¹) * P = Q := by rw [Matrix.mul_assoc, P.nonsing_inv_mul hP, Matrix.mul_one]
  have hrow (i : n) : Q i = ∑ j, ((Q * P⁻¹) i j) • P j := by
    funext k
    simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun A : Matrix n n R => A i k) hQP.symm
  calc
    (∑ i, (P.updateRow i (Q i)).det) = ∑ i, (Q * P⁻¹) i i * P.det := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrow i, Matrix.det_updateRow_sum, smul_eq_mul]
    _ = (Q * P⁻¹).trace * P.det := by rw [Matrix.trace, Finset.sum_mul]; rfl
    _ = P.det * (P⁻¹ * Q).trace := by rw [Matrix.trace_mul_comm, mul_comm]

/-- The logarithmic determinant coefficient of a matrix frame change is the
trace difference of its two connection matrices. -/
theorem trace_inv_mul_gauge (P A B : Matrix n n R) (hP : IsUnit P.det) :
    (P⁻¹ * (P * B - A * P)).trace = B.trace - A.trace := by
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
    P.nonsing_inv_mul hP, Matrix.one_mul]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, P.mul_nonsing_inv hP, Matrix.mul_one]

/-- Determinant-scaled form of `trace_inv_mul_gauge`. -/
theorem det_mul_trace_inv_mul_gauge (P A B : Matrix n n R) (hP : IsUnit P.det) :
    P.det * (P⁻¹ * (P * B - A * P)).trace = P.det * (B.trace - A.trace) := by
  rw [trace_inv_mul_gauge P A B hP]

end Matrix
