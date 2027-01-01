/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.BundleVolumeSpecialLinear
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # Realification of complex matrices in actual bases

Restriction of scalars is applied to the original operator. The resulting real determinant
is the algebraic norm of the complex determinant, so special linear matrices remain special
linear in twice the dimension.
-/

public section
noncomputable section

namespace Smoothability

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The real matrix of the original complex operator, in specified genuine bases. -/
@[expose] def complexMatrixRealification (b : Basis n ℂ V) (c : Basis m ℝ V) :
    Matrix n n ℂ →ₗ[ℝ] Matrix m m ℝ :=
  (LinearMap.toMatrix c c).toLinearMap.comp
    ((LinearMap.restrictScalarsₗ ℝ ℂ V V ℝ).comp ((Matrix.toLin b b).toLinearMap.restrictScalars ℝ))

/-- Recovering the real operator gives precisely restriction of scalars. -/
theorem complexMatrixRealification_toLin (b : Basis n ℂ V) (c : Basis m ℝ V)
    (A : Matrix n n ℂ) :
    Matrix.toLin c c (complexMatrixRealification b c A) =
      (Matrix.toLin b b A).restrictScalars ℝ :=
  Matrix.toLin_toMatrix c c _

/-- Realification preserves the original identity operator. -/
theorem complexMatrixRealification_one (b : Basis n ℂ V) (c : Basis m ℝ V) :
    complexMatrixRealification b c 1 = 1 := by
  change LinearMap.toMatrix c c ((Matrix.toLin b b 1).restrictScalars ℝ) = 1
  rw [Matrix.toLin_one]
  exact LinearMap.toMatrix_id c

/-- Realification preserves composition in the original order. -/
theorem complexMatrixRealification_mul (b : Basis n ℂ V) (c : Basis m ℝ V)
    (A B : Matrix n n ℂ) :
    complexMatrixRealification b c (A * B) =
      complexMatrixRealification b c A * complexMatrixRealification b c B := by
  change LinearMap.toMatrix c c ((Matrix.toLin b b (A * B)).restrictScalars ℝ) = _
  rw [Matrix.toLin_mul b b b]
  change LinearMap.toMatrix c c
    (((Matrix.toLin b b A).restrictScalars ℝ).comp
      ((Matrix.toLin b b B).restrictScalars ℝ)) = _
  exact LinearMap.toMatrix_comp c c c
    ((Matrix.toLin b b A).restrictScalars ℝ) ((Matrix.toLin b b B).restrictScalars ℝ)

/-- The determinant is the norm of the complex determinant. -/
theorem complexMatrixRealification_det (b : Basis n ℂ V) (c : Basis m ℝ V)
    (A : Matrix n n ℂ) :
    (complexMatrixRealification b c A).det = Algebra.norm ℝ A.det := by
  let := Module.Free.of_basis b
  change (LinearMap.toMatrix c c ((Matrix.toLin b b A).restrictScalars ℝ)).det = _
  rw [LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin]

/-- Realification is continuous in the actual finite-dimensional matrix topologies. -/
theorem continuous_complexMatrixRealification (b : Basis n ℂ V) (c : Basis m ℝ V) :
    Continuous (complexMatrixRealification b c) :=
  (complexMatrixRealification b c).continuous_of_finiteDimensional

/-- A determinant-one complex matrix acts by a determinant-one real matrix. -/
@[expose] def complexSpecialLinearRealification (b : Basis n ℂ V) (c : Basis m ℝ V) :
    Matrix.SpecialLinearGroup n ℂ →ₜ* Matrix.SpecialLinearGroup m ℝ := by
  let f : Matrix.SpecialLinearGroup n ℂ → Matrix.SpecialLinearGroup m ℝ :=
    fun A => ⟨complexMatrixRealification b c A,
      (complexMatrixRealification_det b c A).trans (by rw [A.property, map_one])⟩
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, ?_⟩
  · exact Subtype.ext (complexMatrixRealification_one b c)
  · intro A B
    exact Subtype.ext (complexMatrixRealification_mul b c A B)
  · exact ((continuous_complexMatrixRealification b c).comp
      continuous_subtype_val).subtype_mk _

/-- Its real matrix acts as exactly the original complex operator on the same carrier. -/
theorem complexSpecialLinearRealification_toLin (b : Basis n ℂ V) (c : Basis m ℝ V)
    (A : Matrix.SpecialLinearGroup n ℂ) :
    Matrix.toLin c c (complexSpecialLinearRealification b c A : Matrix m m ℝ) =
      (Matrix.toLin b b (A : Matrix n n ℂ)).restrictScalars ℝ :=
  complexMatrixRealification_toLin b c A

open scoped MatrixGroups

/-- The standard real basis on the original complex pair, ordered by the two factors. -/
@[expose] def complexPairRealBasis : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

/-- The canonical real representation used for the original tangent cocycle. -/
@[expose] def complexPairRealRepresentation : SL(2, ℂ) →ₜ* SL(4, ℝ) :=
  complexSpecialLinearRealification (Module.Basis.finTwoProd ℂ) complexPairRealBasis

end Smoothability
