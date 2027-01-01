/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFourQuaternion
public import Smoothability.LinearAlgebra.QuaternionComplexCoordinates
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering

/-! # The actual Spin(4) projection on complex two-space

The quaternion coordinates intertwine the Clifford vector action with the defining SU(2)
representation. This identifies the lifted map on every vector, not just as abstract groups.
-/

public section
noncomputable section
open TauCeti
open scoped Quaternion Matrix

namespace Smoothability

/-- Complex coordinates for the actual real vector representation of Spin(4). -/
@[expose] def spinFourComplexCoordinates : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℂ) :=
  realCliffordFourZeroQuaternionEquiv.toLinearEquiv.trans quaternionComplexCoordinates

/-- The lifted SU(2) action has its standard defining matrix in these real-linear coordinates. -/
theorem specialUnitaryToSpinFour_complex_action (M : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (v : Fin 4 → ℝ) :
    spinFourComplexCoordinates (specialUnitaryToSpinFour M • v) =
      (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ spinFourComplexCoordinates v := by
  change quaternionComplexCoordinates
    (realCliffordFourZeroQuaternionEquiv (specialUnitaryToSpinFour M • v)) = _
  rw [specialUnitaryToSpinFour_action, quaternionComplexCoordinates_specialUnitary_action]
  rfl

/-- The real Spin covering projection acts by the original Clifford vector action. -/
theorem spinFourProjection_apply (s : spinGroup (realCliffordForm 4 0)) (v : Fin 4 → ℝ) :
    ((CliffordAlgebra.realCliffordSpinProjectionZero 4 s :
      TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :
        (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v = s • v := by
  rw [CliffordAlgebra.realCliffordSpinProjectionZero_apply,
    CliffordAlgebra.realCliffordSpinDoubleCoverZero_rightHom,
    CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, CliffordAlgebra.spinGroup_smul_apply]

/-- Projecting the lift through the actual Spin covering gives the standard SU(2) action. -/
theorem specialUnitaryToSpinFour_projection_action
    (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    spinFourComplexCoordinates
      (((CliffordAlgebra.realCliffordSpinProjectionZero 4 (specialUnitaryToSpinFour M) :
        TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :
          (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v) =
      (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ spinFourComplexCoordinates v := by
  rw [spinFourProjection_apply, specialUnitaryToSpinFour_complex_action]

/-- The lift is injective, since its first quaternion factor is the original SU(2) element. -/
theorem specialUnitaryToSpinFour_injective : Function.Injective specialUnitaryToSpinFour := by
  intro M N h
  have hq := congrArg (fun s => (realSpinFourEquivQuaternionUnitaryProd s).1) h
  simp only [specialUnitaryToSpinFour_quaternions] at hq
  exact Quaternion.unitaryEquivSpecialUnitaryGroup.symm.injective hq

/-- The Spin vector quadratic form is the sum of the two complex coordinate norm squares. -/
theorem spinFourComplexCoordinates_normSq (v : Fin 4 → ℝ) :
    ∑ i, Complex.normSq (spinFourComplexCoordinates v i) = realCliffordForm 4 0 v := by
  rw [realCliffordForm_apply 4 0 v]
  simp [spinFourComplexCoordinates, quaternionComplexCoordinates_apply,
    realCliffordFourZeroQuaternionEquiv_apply, Quaternion.toComplexMatrix_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, Complex.normSq_apply]
  ring

/-- The Spin complex coordinate identification retains the standard vector topologies. -/
@[expose] def spinFourComplexCoordinatesContinuousLinearEquiv :
    (Fin 4 → ℝ) ≃L[ℝ] (Fin 2 → ℂ) where
  toLinearEquiv := spinFourComplexCoordinates
  continuous_toFun := spinFourComplexCoordinates.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := spinFourComplexCoordinates.symm.toLinearMap.continuous_of_finiteDimensional

/-- The continuous identification has the same explicit coordinates. -/
theorem spinFourComplexCoordinatesContinuousLinearEquiv_apply (v : Fin 4 → ℝ) :
    spinFourComplexCoordinatesContinuousLinearEquiv v = spinFourComplexCoordinates v := rfl

/-- The inverse continuous identification has the same inverse coordinates. -/
theorem spinFourComplexCoordinatesContinuousLinearEquiv_symm_apply (z : Fin 2 → ℂ) :
    spinFourComplexCoordinatesContinuousLinearEquiv.symm z =
      spinFourComplexCoordinates.symm z := rfl

end Smoothability
