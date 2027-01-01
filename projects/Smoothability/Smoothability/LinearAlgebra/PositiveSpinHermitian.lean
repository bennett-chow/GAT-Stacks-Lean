/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSymbolHermitian
public import Smoothability.LinearAlgebra.PositiveSpinLinearAction
public import Smoothability.LinearAlgebra.PositiveSpinChiralAction

/-! # The literal Hermitian pairing of the original Spin representation

These are algebraic form identities on the original spinor carrier. They do
not install an inner-product norm on its existing Pi norm.
-/

public section
noncomputable section
open scoped Matrix ComplexConjugate
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "Q" => TauCeti.realCliffordForm 4 0

/-- The original Spin matrices preserve the standard Hermitian form on the LEFT. -/
theorem spinRepresentation_conjTranspose_mul (g : spinGroup Q) :
    (spinRepresentation g).conjTranspose * spinRepresentation g = 1 := by
  have h := spinGroup.star_mul_self_of_mem g.property
  rw [CliffordAlgebra.star_def, spinGroup.involute_eq g.property] at h
  have hm := congrArg representation h
  have hm' : (representation (g : CliffordAlgebra Q)).conjTranspose *
      representation (g : CliffordAlgebra Q) = 1 := by
    simpa only [map_mul, representation_reverse, map_one] using hm
  exact hm'

/-- The same original Spin matrices preserve it on the RIGHT as well. -/
theorem spinRepresentation_mul_conjTranspose (g : spinGroup Q) :
    spinRepresentation g * (spinRepresentation g).conjTranspose = 1 := by
  have h := spinGroup.mul_star_self_of_mem g.property
  rw [CliffordAlgebra.star_def, spinGroup.involute_eq g.property] at h
  have hm := congrArg representation h
  have hm' : representation (g : CliffordAlgebra Q) *
      (representation (g : CliffordAlgebra Q)).conjTranspose = 1 := by
    simpa only [map_mul, representation_reverse, map_one] using hm
  exact hm'

/-- The literal standard Hermitian pairing on the SAME original four-coordinate spinor carrier. -/
@[expose] def spinorHermitian : S →ₛₗ[starRingEnd ℂ] S →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun ψ φ => star ψ ⬝ᵥ φ)
    (by intros; simp [star_add, add_dotProduct])
    (by intros; simp [star_smul, smul_dotProduct])
    (by intros; simp [dotProduct_add])
    (by intros; simp [dotProduct_smul])

/-- No norm identification is hidden in the actual finite-sum formula. -/
theorem spinorHermitian_apply (ψ φ : S) :
    spinorHermitian ψ φ = ∑ i : Fin 4, conj (ψ i) * φ i := rfl

/-- Conjugation in the first variable gives the genuine Hermitian symmetry. -/
theorem spinorHermitian_symm (ψ φ : S) :
    spinorHermitian ψ φ = conj (spinorHermitian φ ψ) :=
  Matrix.star_dotProduct ψ φ

/-- The self-pairing is the sum of the ORIGINAL coordinate squared moduli.
It is not asserted equal to the square of the existing Pi norm. -/
theorem spinorHermitian_self (ψ : S) :
    spinorHermitian ψ ψ = ((∑ i : Fin 4, Complex.normSq (ψ i) : ℝ) : ℂ) := by
  rw [spinorHermitian_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_eq_conj_mul_self.symm

/-- The literal pairing is positive on every nonzero original spinor. -/
theorem spinorHermitian_pos (ψ : S) (hψ : ψ ≠ 0) :
    0 < (spinorHermitian ψ ψ).re := by
  rw [spinorHermitian_self, Complex.ofReal_re]
  apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (ψ i))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- Conjugate transpose acts as the adjoint for this exact algebraic pairing. -/
theorem spinorHermitian_mulVec (A : Matrix (Fin 4) (Fin 4) ℂ) (ψ φ : S) :
    spinorHermitian (A *ᵥ ψ) φ = spinorHermitian ψ (A.conjTranspose *ᵥ φ) := by
  change star (A *ᵥ ψ) ⬝ᵥ φ = star ψ ⬝ᵥ (A.conjTranspose *ᵥ φ)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- The original positive symbol is self-adjoint for the literal pairing. -/
theorem spinorHermitian_symbol (v : Fin 4 → ℝ) (ψ φ : S) :
    spinorHermitian (symbol v *ᵥ ψ) φ = spinorHermitian ψ (symbol v *ᵥ φ) := by
  rw [spinorHermitian_mulVec, symbol_conjTranspose]

/-- The actual negative Clifford convention is skew-Hermitian for the SAME pairing. -/
theorem spinorHermitian_negativeSymbol (v : Fin 4 → ℝ) (ψ φ : S) :
    spinorHermitian ((-Complex.I) • (symbol v *ᵥ ψ)) φ =
      -spinorHermitian ψ ((-Complex.I) • (symbol v *ᵥ φ)) := by
  rw [spinorHermitian.map_smulₛₗ, LinearMap.smul_apply,
    spinorHermitian_symbol, (spinorHermitian ψ).map_smul]
  have hI : (starRingEnd ℂ) (-Complex.I) = Complex.I := Complex.conj_neg_I
  rw [hI]
  simp only [smul_eq_mul, neg_mul, neg_neg]

/-- The ORIGINAL Spin action preserves the actual standard Hermitian pairing. -/
theorem spinorHermitian_spin (g : spinGroup Q) (ψ φ : S) :
    spinorHermitian (spinRepresentation g *ᵥ ψ) (spinRepresentation g *ᵥ φ) =
      spinorHermitian ψ φ := by
  rw [spinorHermitian_mulVec, Matrix.mulVec_mulVec,
    spinRepresentation_conjTranspose_mul, Matrix.one_mulVec]

/-- The accepted original complex linear action is the SAME Hermitian action. -/
theorem spinorHermitian_spinLinearRepresentation (g : spinGroup Q) (ψ φ : S) :
    spinorHermitian (spinLinearRepresentation g ψ) (spinLinearRepresentation g φ) =
      spinorHermitian ψ φ := spinorHermitian_spin g ψ φ

/-- Restriction to any original chirality eigenspace retains the same pairing. -/
theorem spinorHermitian_spinEigenspaceRepresentation (g : spinGroup Q) (r : ℂ)
    (ψ φ : Module.End.eigenspace (Matrix.toLin' chirality) r) :
    spinorHermitian (spinEigenspaceRepresentation r g ψ : S)
      (spinEigenspaceRepresentation r g φ : S) = spinorHermitian (ψ : S) (φ : S) :=
  spinorHermitian_spin g ψ φ

end Smoothability.PositiveCliffordQuaternionic
