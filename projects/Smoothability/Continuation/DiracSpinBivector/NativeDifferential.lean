import Continuation.DiracSpinBivector.Centralizer
import Continuation.DiracSpinBivector.BivectorAlgebra
import Smoothability.LinearAlgebra.SpinDifferentialSymbol
import Smoothability.LinearAlgebra.SpinHermitianDifferential

/-! The exact bivector formula for the original Spin representation differential. -/
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.Operator Manifold ContDiff
namespace Smoothability.PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "S" => Fin 4 → ℂ
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "RMat" => Matrix (Fin 4) (Fin 4) ℝ

private theorem matrix_eq_bivector (A : RMat) (D : Mat) (hA : A.transpose = -A)
    (hC : ∀ v : Fin 4 → ℝ, D * symbol v - symbol v * D = symbol (A *ᵥ v))
    (hQ : ∀ ψ : S, D *ᵥ quaternionic ψ = quaternionic (D *ᵥ ψ))
    (hH : ∀ ψ φ : S,
      spinorHermitian (D *ᵥ ψ) φ + spinorHermitian ψ (D *ᵥ φ) = 0) :
    D = (1 / 4 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) := by
  let T : Mat := ∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
    (symbol (Pi.single i 1) * symbol (Pi.single j 1))
  let E : Mat := (1 / 4 : ℂ) • T
  have hTC (v : Fin 4 → ℝ) : T * symbol v - symbol v * T =
      (4 : ℂ) • symbol (A *ᵥ v) := by
    rw [show T = _ from rfl, symbol_bivector_commutator, hA, sub_neg_eq_add,
      Matrix.add_mulVec, map_add, smul_add]
    rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul]
  have hEC (v : Fin 4 → ℝ) : E * symbol v - symbol v * E = symbol (A *ᵥ v) := by
    change ((1 / 4 : ℂ) • T) * symbol v - symbol v * ((1 / 4 : ℂ) • T) = _
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hTC, smul_smul]
    norm_num only [show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul]
  have hEQ (ψ : S) : E *ᵥ quaternionic ψ = quaternionic (E *ᵥ ψ) := by
    change ((1 / 4 : ℂ) • T) *ᵥ quaternionic ψ = quaternionic (((1 / 4 : ℂ) • T) *ᵥ ψ)
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, quaternionic_smul]
    have hTQ := quaternionic_bivector_sum A ψ
    change quaternionic (T *ᵥ ψ) = T *ᵥ quaternionic ψ at hTQ
    rw [hTQ]
    norm_num [map_ofNat]
  have hEH : E.conjTranspose = -E := by
    change ((1 / 4 : ℂ) • T).conjTranspose = -((1 / 4 : ℂ) • T)
    rw [Matrix.conjTranspose_smul, show T.conjTranspose = -T from bivector_sum_conjTranspose A hA]
    norm_num [Complex.star_def, smul_neg]
  have hEH' (ψ φ : S) :
      spinorHermitian (E *ᵥ ψ) φ + spinorHermitian ψ (E *ᵥ φ) = 0 := by
    rw [spinorHermitian_mulVec, hEH, Matrix.neg_mulVec, map_neg, neg_add_cancel]
  change D = E
  apply sub_eq_zero.mp
  apply eq_zero_of_commutes_symbol_of_quaternionic_of_skewHermitian (D - E)
  · intro v
    have hd := sub_eq_iff_eq_add.mp (hC v)
    have he := sub_eq_iff_eq_add.mp (hEC v)
    rw [sub_mul, mul_sub, hd, he]
    abel
  · intro ψ
    simp only [Matrix.sub_mulVec, map_sub, hQ, hEQ]
  · intro ψ φ
    simp only [Matrix.sub_mulVec, map_sub, LinearMap.sub_apply]
    linear_combination hH ψ φ - hEH' ψ φ

/-- The original projection lift and original representation differential have the exact
positive-Clifford bivector normalization, with no reference operator substituted. -/
theorem toMatrix_spinLinearRepresentationDifferential
    (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    LinearMap.toMatrix'
      (spinLinearRepresentationDifferential (spinConnectionTangentLift A)).toLinearMap =
      (1 / 4 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, ((A : RMat) i j : ℂ) •
        (symbol (Pi.single i 1) * symbol (Pi.single j 1))) := by
  let D := spinLinearRepresentationDifferential (spinConnectionTangentLift A)
  apply matrix_eq_bivector (A : RMat) (LinearMap.toMatrix' D.toLinearMap)
    ((LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ (A : RMat)).mp A.property)
  · intro v
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    simpa only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, D] using!
      spinLinearRepresentationDifferential_symbol A v ψ
  · intro ψ
    simpa only [LinearMap.toMatrix'_mulVec, D] using!
      spinLinearRepresentationDifferential_quaternionic (spinConnectionTangentLift A) ψ
  · intro ψ φ
    simpa only [LinearMap.toMatrix'_mulVec, D] using!
      spinLinearRepresentationDifferential_hermitian (spinConnectionTangentLift A) ψ φ

end Smoothability.PositiveCliffordQuaternionic
