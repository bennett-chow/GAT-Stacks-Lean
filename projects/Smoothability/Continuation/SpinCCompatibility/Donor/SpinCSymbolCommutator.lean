import Continuation.SpinCCompatibility.Donor.InfinitesimalSpin4

/-! # The SpinC infinitesimal Clifford covariance from the proved basis commutators -/
noncomputable section
namespace IndexTheory.Index.Spin4
open TwoFormRepresentation4
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The exact donor covariance, proved by linearity from the already checked four basis laws. -/
theorem spinCMatrix_symbol_commutator (u : SpinCCoefficients)
    (v : EuclideanSpace ℝ (Fin 4)) :
    spinCMatrix u * symbol v - symbol v * spinCMatrix u =
      symbol ((skewMatrix u.1).toEuclideanLin v) := by
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] SpinMatrix :=
    (LinearMap.mulLeft ℝ (spinCMatrix u)).comp symbol -
      (LinearMap.mulRight ℝ (spinCMatrix u)).comp symbol
  have hL : L = symbol.comp (skewMatrix u.1).toEuclideanLin := by
    apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
    intro k
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change spinCMatrix u * symbol (EuclideanSpace.single k 1) -
      symbol (EuclideanSpace.single k 1) * spinCMatrix u = _
    have hs : symbol (EuclideanSpace.single k 1) = clifford k := by
      simpa only [representation_symbol] using representation_basis k
    rw [hs, spinCMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [add_sub_add_right_eq_sub]
    rw [spinLift_commutator]
    change symbolComplex (fun i => ((skewMatrix u.1) i k : ℂ)) =
      symbol ((skewMatrix u.1).toEuclideanLin (EuclideanSpace.single k 1))
    rw [Matrix.toLpLin_apply]
    simp only [symbol, PiLp.ofLp_single, Matrix.mulVec_single_one,
      Matrix.col_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] SpinMatrix => T v) hL

end IndexTheory.Index.Spin4
