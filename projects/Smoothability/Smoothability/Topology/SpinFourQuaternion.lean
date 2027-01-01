/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Compact
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Four
public import Mathlib.Topology.Instances.Matrix

/-! # The topological quaternion model of Spin(4)

The existing algebraic equivalences are upgraded with the original subspace topologies.
The left quaternion factor gives a continuous multiplicative lift of SU(2) to Spin(4).
-/

public section
noncomputable section
open scoped Quaternion
open TauCeti

namespace Smoothability

/-- The quaternion matrix representation is continuous on the unit quaternions. -/
theorem continuous_quaternionUnitaryEquivSpecialUnitary :
    Continuous (Quaternion.unitaryEquivSpecialUnitaryGroup :
      unitary ℍ[ℝ] → Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  apply continuous_induced_rng.2
  simp only [Function.comp_def, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply]
  exact Quaternion.toComplexMatrix.toLinearMap.continuous_of_finiteDimensional.comp
    continuous_subtype_val

/-- The standard quaternion model identifies SU(2) as a topological group. -/
@[expose] def quaternionUnitaryContinuousMulEquivSpecialUnitary :
    unitary ℍ[ℝ] ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let _ : CompactSpace (unitary ℍ[ℝ]) :=
    Quaternion.unitaryHomeomorphSphere.symm.compactSpace
  exact ContinuousMulEquiv.mk Quaternion.unitaryEquivSpecialUnitaryGroup
    continuous_quaternionUnitaryEquivSpecialUnitary
    (continuous_quaternionUnitaryEquivSpecialUnitary.continuous_symm_of_equiv_compact_to_t2
      (f := Quaternion.unitaryEquivSpecialUnitaryGroup.toEquiv))

/-- The topological SU(2) equivalence retains the standard quaternion matrix formula. -/
theorem quaternionUnitaryContinuousMulEquivSpecialUnitary_apply (q : unitary ℍ[ℝ]) :
    quaternionUnitaryContinuousMulEquivSpecialUnitary q =
      Quaternion.unitaryEquivSpecialUnitaryGroup q := rfl

/-- The inverse topological equivalence retains the standard algebraic inverse. -/
theorem quaternionUnitaryContinuousMulEquivSpecialUnitary_symm_apply
    (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    quaternionUnitaryContinuousMulEquivSpecialUnitary.symm M =
      Quaternion.unitaryEquivSpecialUnitaryGroup.symm M := rfl

/-- The quaternion-pair model of Spin(4) is continuous for its Clifford subspace topology. -/
theorem continuous_spinFourEquivQuaternionUnitaryProd :
    Continuous (realSpinFourEquivQuaternionUnitaryProd :
      spinGroup (realCliffordForm 4 0) → unitary ℍ[ℝ] × unitary ℍ[ℝ]) := by
  let _ : IsTopologicalAddGroup (CliffordAlgebra.even (realCliffordForm 4 0)) :=
    (CliffordAlgebra.even (realCliffordForm 4 0)).toSubmodule.isTopologicalAddGroup
  have hi : Continuous (fun s =>
      CliffordAlgebra.evenUnitaryGroupEvenPart (realCliffordForm 4 0)
        (CliffordAlgebra.spinGroupToEvenUnitary (realCliffordForm 4 0) s)) := by
    apply continuous_induced_rng.2
    have heq : Subtype.val ∘ (fun s =>
        CliffordAlgebra.evenUnitaryGroupEvenPart (realCliffordForm 4 0)
          (CliffordAlgebra.spinGroupToEvenUnitary (realCliffordForm 4 0) s)) =
        fun s : spinGroup (realCliffordForm 4 0) =>
          (s : CliffordAlgebra (realCliffordForm 4 0)) := by
      funext s
      simp only [Function.comp_apply, CliffordAlgebra.coe_evenUnitaryGroupEvenPart,
        CliffordAlgebra.coe_spinGroupToEvenUnitary_apply]
      rfl
    rw [heq]
    exact continuous_subtype_val
  have hp :=
    realCliffordFourZeroEvenEquivQuaternionProd.toLinearMap.continuous_of_finiteDimensional.comp hi
  have heq : (fun s : spinGroup (realCliffordForm 4 0) =>
      (((realSpinFourEquivQuaternionUnitaryProd s).1 : ℍ[ℝ]),
        ((realSpinFourEquivQuaternionUnitaryProd s).2 : ℍ[ℝ]))) =
      fun s => realCliffordFourZeroEvenEquivQuaternionProd
        (CliffordAlgebra.evenUnitaryGroupEvenPart (realCliffordForm 4 0)
          (CliffordAlgebra.spinGroupToEvenUnitary (realCliffordForm 4 0) s)) := by
    funext s
    exact coe_realSpinFourEquivQuaternionUnitaryProd_apply s
  change Continuous (fun s => realCliffordFourZeroEvenEquivQuaternionProd
    (CliffordAlgebra.evenUnitaryGroupEvenPart (realCliffordForm 4 0)
      (CliffordAlgebra.spinGroupToEvenUnitary (realCliffordForm 4 0) s))) at hp
  rw [← heq] at hp
  exact (hp.fst.subtype_mk _).prodMk (hp.snd.subtype_mk _)

/-- The two unit-quaternion factors identify the original Spin(4) topological group. -/
@[expose] def spinFourContinuousMulEquivQuaternionUnitaryProd :
    spinGroup (realCliffordForm 4 0) ≃ₜ* unitary ℍ[ℝ] × unitary ℍ[ℝ] :=
  ContinuousMulEquiv.mk realSpinFourEquivQuaternionUnitaryProd
    continuous_spinFourEquivQuaternionUnitaryProd
    (continuous_spinFourEquivQuaternionUnitaryProd.continuous_symm_of_equiv_compact_to_t2
      (f := realSpinFourEquivQuaternionUnitaryProd.toEquiv))

/-- The topological Spin(4) equivalence has the original algebraic forward map. -/
theorem spinFourContinuousMulEquivQuaternionUnitaryProd_apply
    (s : spinGroup (realCliffordForm 4 0)) :
    spinFourContinuousMulEquivQuaternionUnitaryProd s =
      realSpinFourEquivQuaternionUnitaryProd s := rfl

/-- The topological Spin(4) equivalence has the original algebraic inverse map. -/
theorem spinFourContinuousMulEquivQuaternionUnitaryProd_symm_apply
    (q : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    spinFourContinuousMulEquivQuaternionUnitaryProd.symm q =
      realSpinFourEquivQuaternionUnitaryProd.symm q := rfl

/-- Inclusion of SU(2) as the left quaternion factor of the actual Clifford Spin(4) group. -/
@[expose] def specialUnitaryToSpinFour : Matrix.specialUnitaryGroup (Fin 2) ℂ →ₜ*
    spinGroup (realCliffordForm 4 0) where
  toFun M := spinFourContinuousMulEquivQuaternionUnitaryProd.symm
    (quaternionUnitaryContinuousMulEquivSpecialUnitary.symm M, 1)
  map_one' := by simp
  map_mul' M N := by
    rw [← map_mul]
    congr 1
    ext <;> simp
  continuous_toFun := spinFourContinuousMulEquivQuaternionUnitaryProd.symm.continuous.comp
    (quaternionUnitaryContinuousMulEquivSpecialUnitary.symm.continuous.prodMk continuous_const)

/-- The lift has exactly the prescribed quaternion factor and trivial second factor. -/
theorem specialUnitaryToSpinFour_quaternions (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    realSpinFourEquivQuaternionUnitaryProd (specialUnitaryToSpinFour M) =
      (Quaternion.unitaryEquivSpecialUnitaryGroup.symm M, 1) := by
  exact spinFourContinuousMulEquivQuaternionUnitaryProd.apply_symm_apply _

/-- The actual Clifford vector action of the lift is left quaternion multiplication. -/
theorem specialUnitaryToSpinFour_action (M : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (v : Fin 4 → ℝ) :
    realCliffordFourZeroQuaternionEquiv (specialUnitaryToSpinFour M • v) =
      (Quaternion.unitaryEquivSpecialUnitaryGroup.symm M : ℍ[ℝ]) *
        realCliffordFourZeroQuaternionEquiv v := by
  rw [realSpinFourEquivQuaternionUnitaryProd_action, specialUnitaryToSpinFour_quaternions]
  simp

end Smoothability
