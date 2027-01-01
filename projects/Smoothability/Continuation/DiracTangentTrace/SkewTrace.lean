import Mathlib.LinearAlgebra.Matrix.Trace

/-! Trace pairing for skew matrices over an arbitrary nonunital nonassociative ring. -/
namespace Matrix
variable {R n : Type*} [NonUnitalNonAssocRing R] [Fintype n]

/-- The entrywise pairing with a skew matrix is the negative trace of the product. -/
theorem sum_mul_eq_neg_trace_mul_of_transpose_eq_neg
    (A B : Matrix n n R) (hB : B.transpose = -B) :
    ∑ i, ∑ j, A i j * B i j = -trace (A * B) := by
  have hb (i j : n) : B i j = -B j i := congrFun (congrFun hB j) i
  simp only [trace, diag, mul_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hb i j, mul_neg]

end Matrix
