import Continuation.SpinCCompatibility.ModelCompatibility
import Continuation.SpinCCompatibility.Donor.InfinitesimalSpin4
import Smoothability.LinearAlgebra.SpinDifferentialSymbol
import Smoothability.LinearAlgebra.SpinHermitianDifferential

/-! # Identification of the actual infinitesimal Spin connection

Clifford covariance identifies the coefficient up to a scalar. The original
quaternionic and Hermitian identities force the positive-block trace to vanish,
so that scalar vanishes. No connection compatibility is an input.
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.Operator Manifold ContDiff
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

open PositiveCliffordQuaternionic TwoFormRepresentation4
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "S" => Fin 4 → ℂ
local notation "Skew" => LieAlgebra.Orthogonal.so (Fin 4) ℝ

/-- The coordinate matrix of the accepted actual representation differential. -/
def infinitesimalMatrix (A : Skew) : Mat :=
  LinearMap.toMatrix' (spinLinearRepresentationDifferential
    (spinConnectionTangentLift A)).toLinearMap

theorem infinitesimalMatrix_mulVec (A : Skew) (ψ : S) :
    infinitesimalMatrix A *ᵥ ψ =
      spinLinearRepresentationDifferential (spinConnectionTangentLift A) ψ :=
  LinearMap.toMatrix'_mulVec _ _

/-- Differentiated covariance for the original positive Clifford symbol. -/
theorem infinitesimalMatrix_positive_commutator (A : Skew) (v : Fin 4 → ℝ) :
    infinitesimalMatrix A * symbol v - symbol v * infinitesimalMatrix A =
      symbol ((A : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  simpa only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, infinitesimalMatrix_mulVec] using
    spinLinearRepresentationDifferential_symbol A v (Pi.single j 1)

/-- The exact negative-symbol commutator has the same tangent coefficient. -/
theorem infinitesimalMatrix_commutator (A : Skew) (v : Fin 4 → ℝ) :
    infinitesimalMatrix A * Spin4.symbol (WithLp.toLp 2 v) -
        Spin4.symbol (WithLp.toLp 2 v) * infinitesimalMatrix A =
      Spin4.symbol (WithLp.toLp 2 ((A : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v)) := by
  rw [← native_clifford_eq v, ← native_clifford_eq]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub,
    infinitesimalMatrix_positive_commutator]

/-- A quaternionic skew-Hermitian operator has zero positive-chirality trace. -/
theorem operator_positiveTrace_zero (D : S →L[ℂ] S)
    (hJ : ∀ ψ, D (quaternionic ψ) = quaternionic (D ψ))
    (hH : ∀ ψ φ, spinorHermitian (D ψ) φ + spinorHermitian ψ (D φ) = 0) :
    Spin4.positiveTrace (LinearMap.toMatrix' D.toLinearMap) = 0 := by
  have hj := congrFun (hJ (Pi.single 0 1)) 3
  have he : quaternionic (Pi.single 0 (1 : ℂ)) = Pi.single 3 1 := by
    ext i
    fin_cases i <;> simp [quaternionic]
  rw [he] at hj
  have hdiag : D (Pi.single 3 1) 3 = conj (D (Pi.single 0 1) 0) := hj
  have hzero : conj (D (Pi.single 0 1) 0) + D (Pi.single 0 1) 0 = 0 := by
    simpa [spinorHermitian_apply, Fin.sum_univ_succ] using
      hH (Pi.single 0 1) (Pi.single 0 1)
  rw [Spin4.positiveTrace_eq]
  change D (Pi.single 0 1) 0 + D (Pi.single 3 1) 3 = 0
  rw [hdiag, add_comm]
  exact hzero

/-- Quaternionic symmetry and the genuine Hermitian metric remove the scalar freedom. -/
theorem infinitesimalMatrix_positiveTrace (A : Skew) :
    Spin4.positiveTrace (infinitesimalMatrix A) = 0 :=
  operator_positiveTrace_zero _
    (spinLinearRepresentationDifferential_quaternionic (spinConnectionTangentLift A))
    (spinLinearRepresentationDifferential_hermitian (spinConnectionTangentLift A))

/-- The same original skew coefficient is exactly recovered from its six entries. -/
theorem skewMatrix_original (A : Skew) :
    skewMatrix (fun p => (A : Matrix (Fin 4) (Fin 4) ℝ) (pairFirst p) (pairSecond p)) =
      (A : Matrix (Fin 4) (Fin 4) ℝ) := by
  apply skewMatrix_entries
  intro i j
  exact congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).mp A.property) i) j

/-- The accepted inverse-projection differential is the donor's canonical spin lift. -/
theorem infinitesimalMatrix_eq_spinLift (A : Skew) :
    infinitesimalMatrix A =
      Spin4.spinLift (fun p => (A : Matrix (Fin 4) (Fin 4) ℝ) (pairFirst p) (pairSecond p)) := by
  let u : Spin4.SpinCCoefficients :=
    ((fun p => (A : Matrix (Fin 4) (Fin 4) ℝ) (pairFirst p) (pairSecond p)), 0)
  have hu : Spin4.spinCMatrix u = Spin4.spinLift u.1 := by simp [Spin4.spinCMatrix, u]
  rw [← hu]
  apply Spin4.spinCMatrix_unique
  · intro i
    have h := infinitesimalMatrix_commutator A (Pi.single i 1)
    have hi : Spin4.symbol (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = Spin4.clifford i := by
      have he : WithLp.toLp 2 (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
        ext j
        simp [Pi.single_apply, eq_comm]
      rw [he, ← Spin4.representation_symbol, Spin4.representation_basis]
    rw [hu, Spin4.spinLift_commutator]
    rw [hi] at h
    rw [skewMatrix_original]
    simpa [Spin4.symbol, Matrix.mulVec_single_one, u] using h
  · exact infinitesimalMatrix_positiveTrace A

/-- Equality on arbitrary original spinors, for the exact zero determinant coefficient. -/
theorem model_connection_coefficient (A : Skew) (ψ : S) :
    modelEquiv (spinLinearRepresentationDifferential (spinConnectionTangentLift A) ψ) =
      Spin4.matrixAction
        (Spin4.spinCMatrix
          ((fun p => (A : Matrix (Fin 4) (Fin 4) ℝ) (pairFirst p) (pairSecond p)), 0))
        (modelEquiv ψ) := by
  rw [← infinitesimalMatrix_mulVec, infinitesimalMatrix_eq_spinLift]
  simp only [Spin4.spinCMatrix, zero_div, zero_smul, add_zero]
  rfl

end Smoothability.SpinSpinCCompatibility
