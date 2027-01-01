/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinProjectionLocalDiffeomorph
public import Smoothability.LinearAlgebra.SpinQuaternionicDifferential
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Canonical inversion of the actual Spin projection differential

Skew coefficients are mapped to the original tangent space at the Spin identity.
The projection equation explicitly transports only along the true map-one equation.
-/

public section
noncomputable section
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace Smoothability
open TauCeti TauCeti.CliffordAlgebra

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Q₄" => realCliffordForm 4 0
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SORange" => MonoidHom.range
  (QuadraticMap.specialOrthogonalToGeneralLinear (Q₄ : QuadraticForm ℝ (Fin 4 → ℝ)))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SOModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SORange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "SOI" => 𝓘(ℝ, SOModel)
local notation "π₄" => realCliffordSpinToSpecialOrthogonalSmoothRange 4
local notation "qSO" => realCliffordSpecialOrthogonalLieEquivSo 4
local notation "eSpin" => leftInvariantDerivationLieEquivGroupLieAlgebra
  (ContMDiffMul.isInteriorPoint (I := SpinI) (n := ∞) (by simp) (1 : SpinRange))
local notation "eSO" => leftInvariantDerivationLieEquivGroupLieAlgebra
  (ContMDiffMul.isInteriorPoint (I := SOI) (n := ∞) (by simp) (1 : SORange))
local notation "Lπ" => LieEquiv.ofBijective (lieMap π₄) (spinProjection_lieMap_bijective 4)

/-- Lift an actual skew coefficient by the inverse actual projection Lie map,
then the canonical evaluation at identity. Continuity follows from finite dimension. -/
@[expose] def spinConnectionTangentLift :
    LieAlgebra.Orthogonal.so (Fin 4) ℝ →L[ℝ] TangentSpace SpinI (1 : SpinRange) :=
  LinearMap.toContinuousLinearMap ((eSpin).toLinearEquiv.toLinearMap.comp
    ((Lπ).symm.toLinearEquiv.toLinearMap.comp (qSO).symm.toLinearEquiv.toLinearMap))

/-- The point formula uses the three canonical equivalences without a model-space cast. -/
theorem spinConnectionTangentLift_apply (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    spinConnectionTangentLift A = (eSpin) ((Lπ).symm ((qSO).symm A)) := rfl

private theorem tangent_eq_transport {z z' : SORange} (hz : z = z')
    (w : TangentSpace SOI z) :
    Eq.ndrec (motive := fun y => TangentSpace SOI y) w hz =
      (show TangentSpace SOI z' from w) := by
  subst z'
  rfl

private theorem spinConnectionTangentLift_projection_raw
    (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    mfderiv SpinI SOI π₄ (1 : SpinRange) (spinConnectionTangentLift A) =
      (eSO) ((qSO).symm A) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap π₄
    ((Lπ).symm ((qSO).symm A))
  have hL : lieMap π₄ ((Lπ).symm ((qSO).symm A)) = (qSO).symm A :=
    (Lπ).apply_symm_apply _
  exact h.symm.trans
    (congrArg (fun D : LeftInvariantDerivation SOI SORange => (eSO) D) hL)

/-- Applying the ACTUAL projection differential recovers the original coefficient
in its canonical SO tangent coordinates. Target transport is solely along map_one. -/
theorem mfderiv_spinConnectionTangentLift (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    Eq.ndrec (motive := fun y => TangentSpace SOI y)
      (mfderiv SpinI SOI π₄ (1 : SpinRange) (spinConnectionTangentLift A))
      (map_one π₄) = (eSO) ((qSO).symm A) :=
  (tangent_eq_transport (map_one π₄)
    (mfderiv SpinI SOI π₄ (1 : SpinRange) (spinConnectionTangentLift A))).trans
      (spinConnectionTangentLift_projection_raw A)

/-- The canonical coefficient lift is bijective; no zero or scale collapse is possible. -/
theorem spinConnectionTangentLift_bijective : Function.Bijective spinConnectionTangentLift := by
  change Function.Bijective (fun A => (eSpin) ((Lπ).symm ((qSO).symm A)))
  exact (eSpin).bijective.comp ((Lπ).symm.bijective.comp (qSO).symm.bijective)

end Smoothability
