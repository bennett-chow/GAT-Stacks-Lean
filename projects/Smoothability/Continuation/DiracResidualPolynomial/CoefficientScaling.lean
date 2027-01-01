import Continuation.DiracGaussianResidual.Polynomial

/-! Multiplication of Gaussian polynomial coefficients by a spatial scalar. -/

noncomputable section

namespace DifferentialGeometry.Analysis.HeatEquation

variable {M : Type*} {V : M → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]

/-- A spatial scalar multiplying every coefficient factors out of the entire finite
Gaussian polynomial, with no regularity or nonzero-time premise. -/
theorem bundleGaussianPolynomial_smul_coefficients (d : ℝ) (e χ : M → ℝ)
    (a : ℕ → ∀ x, V x) (N : ℕ) (t : ℝ) (q : M) :
    bundleGaussianPolynomial d e (fun k x => χ x • a k x) N t q =
      χ q • bundleGaussianPolynomial d e a N t q := by
  simp only [bundleGaussianPolynomial, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

end DifferentialGeometry.Analysis.HeatEquation
