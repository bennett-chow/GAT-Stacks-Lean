import Continuation.SpinCCompatibility.RepresentationCompatibility
import Smoothability.LinearAlgebra.PositiveSpinHermitian

/-! # Tangent and Hermitian model compatibility for the genuine quotient map -/

noncomputable section
open scoped Matrix ComplexConjugate
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "N" => negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4))
local notation "S" => Fin 4 → ℂ
local notation "P" => PositiveCliffordQuaternionic.chirality

/-- The donor's chosen tangent action is the canonical Clifford vector action. -/
theorem donor_tangentAction_eq (g : Spin4.CliffordSpin4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    Spin4.spinTangentAction g v = CliffordAlgebra.spinVectorAction N g v := by
  apply Spin4.cliffordVector_injective
  change cliffordSymbol (Spin4.spinTangentAction g v) = _
  rw [Spin4.spinTangentAction_clifford, CliffordAlgebra.ι_spinVectorAction_apply]
  rfl

/-- The genuine quotient tangent representation preserves the original projection. -/
theorem spinToSpinC_tangent (g : spinGroup Q) (v : Fin 4 → ℝ) :
    Spin4.spinCTangentIsometry (spinToSpinC g) (WithLp.toLp 2 v) =
      WithLp.toLp 2 (g • v) := by
  change Spin4.spinCTangentIsometry (QuotientGroup.mk (donorSpinEquiv g, (1 : Circle)))
    (WithLp.toLp 2 v) = _
  rw [Spin4.spinCTangentIsometry_mk]
  change Spin4.spinTangentAction (donorSpinEquiv g) (WithLp.toLp 2 v) = _
  rw [donor_tangentAction_eq]
  change CliffordAlgebra.spinVectorAction N
    (negativeCoordinateIsometry.toIsometry.spinGroupMap
      (CliffordAlgebra.spinGroupEquivNeg Q g)) (negativeCoordinateIsometry v) = _
  have h := QuadraticMap.Isometry.spinGroupMap_spinVectorAction
    negativeCoordinateIsometry.toIsometry (CliffordAlgebra.spinGroupEquivNeg Q g) v
  rw [CliffordAlgebra.spinVectorAction_spinGroupEquivNeg] at h
  exact h

/-- Literal coordinate transport, with its finite-dimensional continuous linear structure. -/
def modelEquiv : S ≃L[ℂ] Spin4.SpinorFiber :=
  (WithLp.linearEquiv 2 ℂ S).symm.toContinuousLinearEquiv

/-- Clifford multiplication agrees on the original carriers, with no remaining phase. -/
theorem model_clifford (v : Fin 4 → ℝ) (ψ : S) :
    Spin4.fiberSymbol (WithLp.toLp 2 v) (modelEquiv ψ) =
      modelEquiv (((-Complex.I) • PositiveCliffordQuaternionic.symbol v) *ᵥ ψ) := by
  rw [native_clifford_eq, Spin4.fiberSymbol_eq]
  rfl

/-- The coordinate transport preserves the actual Hermitian forms. -/
theorem model_hermitian (ψ φ : S) :
    inner ℂ (modelEquiv ψ) (modelEquiv φ) =
      PositiveCliffordQuaternionic.spinorHermitian ψ φ := by
  simp [modelEquiv, PiLp.inner_apply, PositiveCliffordQuaternionic.spinorHermitian_apply,
    RCLike.inner_apply, mul_comm]

/-- Both constructions use the identical chirality involution. -/
theorem model_chirality (ψ : S) :
    Spin4.fiberChirality (modelEquiv ψ) = modelEquiv (P *ᵥ ψ) := by
  rw [Spin4.fiberChirality, ← chirality_eq]
  rfl

/-- The actual eigenspace condition is equivalent under the coordinate transport. -/
theorem model_mem_eigenspace (r : ℂ) (ψ : S) :
    modelEquiv ψ ∈ Module.End.eigenspace Spin4.fiberChirality r ↔
      ψ ∈ Module.End.eigenspace (Matrix.toLin' P) r := by
  simp only [Module.End.mem_eigenspace_iff, model_chirality]
  change modelEquiv (P *ᵥ ψ) = r • modelEquiv ψ ↔ P *ᵥ ψ = r • ψ
  rw [← map_smul modelEquiv, modelEquiv.injective.eq_iff]

/-- The coordinate map restricts to the original chirality eigenspaces. -/
def chiralModelEquiv (r : ℂ) :
    Module.End.eigenspace (Matrix.toLin' P) r ≃ₗ[ℂ]
      Module.End.eigenspace Spin4.fiberChirality r where
  toFun ψ := ⟨modelEquiv ψ, (model_mem_eigenspace r ψ).mpr ψ.property⟩
  invFun ψ := ⟨modelEquiv.symm ψ, (model_mem_eigenspace r (modelEquiv.symm ψ)).mp
    (by simp)⟩
  left_inv ψ := Subtype.ext (modelEquiv.symm_apply_apply ψ)
  right_inv ψ := Subtype.ext (modelEquiv.apply_symm_apply ψ)
  map_add' ψ φ := Subtype.ext (map_add modelEquiv (ψ : S) (φ : S))
  map_smul' a ψ := Subtype.ext (map_smul modelEquiv a (ψ : S))

/-- Genuine group actions intertwine on the original full spinor models. -/
theorem model_spin_action (g : spinGroup Q) (ψ : S) :
    Spin4.spinCFiberRepresentation (spinToSpinC g) (modelEquiv ψ) =
      modelEquiv (PositiveCliffordQuaternionic.spinRepresentation g *ᵥ ψ) := by
  change (Spin4.spinCMatrixRepresentation (spinToSpinC g) : Spin4.SpinMatrix).toEuclideanLin
    (modelEquiv ψ) = _
  rw [spinC_representation_eq]
  rfl

end Smoothability.SpinSpinCCompatibility
