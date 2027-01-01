import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4

/-! Basis independence of bilinear and quadratic contractions against the original metric. -/
noncomputable section
namespace OrthonormalBasis
variable {E W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommMonoid W] [Module ℝ W] [AddCommMonoid Z] [Module ℝ Z]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Contracting both variables of a bilinear operator quadratically is independent
of the real orthonormal basis. The target pairing may be any vector-valued bilinear map. -/
theorem sum_bilinear_quadratic_eq (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (A : E →ₗ[ℝ] E →ₗ[ℝ] W) (Q : W →ₗ[ℝ] W →ₗ[ℝ] Z) :
    (∑ i, ∑ j, Q (A (b i) (b j)) (A (b i) (b j))) =
      ∑ k, ∑ l, Q (A (c k) (c l)) (A (c k) (c l)) := by
  calc
    _ = ∑ i, ∑ l, Q (A (b i) (c l)) (A (b i) (c l)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact b.sum_bilinear_diag_eq c (Q.compl₁₂ (A (b i)) (A (b i)))
    _ = ∑ l, ∑ i, Q (A (b i) (c l)) (A (b i) (c l)) := Finset.sum_comm
    _ = ∑ l, ∑ k, Q (A (c k) (c l)) (A (c k) (c l)) := by
      apply Finset.sum_congr rfl
      intro l _
      exact b.sum_bilinear_diag_eq c (Q.compl₁₂ (A.flip (c l)) (A.flip (c l)))
    _ = _ := Finset.sum_comm

end OrthonormalBasis
