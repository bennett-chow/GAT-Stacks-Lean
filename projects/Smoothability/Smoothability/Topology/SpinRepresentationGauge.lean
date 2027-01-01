/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinProjectionTranslation
public import Smoothability.LinearAlgebra.SpinRepresentationTranslation

/-! # Transfer of the actual projected gauge equation to original spinors

Only the projected matrix equation is a premise. The represented equation is
forced by the injective actual projection differential and exact translations.
-/

public section
noncomputable section
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
open TauCeti TauCeti.CliffordAlgebra
namespace Smoothability
open PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Q₄" => realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "ρ" => (fun g : SpinRange => spinLinearRepresentation
  (ContinuousMulEquiv.symm (realCliffordSpinContinuousMulEquivUnitsRange 4) g))

/-- The original projected gauge equation forces the original represented one.
No represented compatibility or faithfulness hypothesis is supplied. -/
theorem spinRepresentation_gauge_of_projection (g : SpinRange)
    (X : TangentSpace SpinI g) (A B : LieAlgebra.Orthogonal.so (Fin 4) ℝ)
    (hP : mvfderiv SpinI spinProjectionMatrix g X + (B : Mat) * spinProjectionMatrix g =
      spinProjectionMatrix g * (A : Mat)) :
    mvfderiv SpinI ρ g X +
        (spinLinearRepresentationDifferential (spinConnectionTangentLift B)).comp (ρ g) =
      (ρ g).comp (spinLinearRepresentationDifferential (spinConnectionTangentLift A)) := by
  let l : TangentSpace SpinI g :=
    Eq.ndrec (motive := fun z => TangentSpace SpinI z)
      (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange)
        (spinConnectionTangentLift A)) (mul_one g)
  let r : TangentSpace SpinI g :=
    Eq.ndrec (motive := fun z => TangentSpace SpinI z)
      (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange)
        (spinConnectionTangentLift B)) (one_mul g)
  have hL : mvfderiv SpinI spinProjectionMatrix g l =
      spinProjectionMatrix g * (A : Mat) :=
    (mvfderiv_spinProjectionMatrix_left_translation g (spinConnectionTangentLift A)).trans
      (congrArg (fun Z : Mat => spinProjectionMatrix g * Z)
        (mvfderiv_spinProjectionMatrix_lift A))
  have hR : mvfderiv SpinI spinProjectionMatrix g r =
      (B : Mat) * spinProjectionMatrix g :=
    (mvfderiv_spinProjectionMatrix_right_translation g (spinConnectionTangentLift B)).trans
      (congrArg (fun Z : Mat => Z * spinProjectionMatrix g)
        (mvfderiv_spinProjectionMatrix_lift B))
  have hY : mvfderiv SpinI spinProjectionMatrix g (l - r) =
      spinProjectionMatrix g * (A : Mat) - (B : Mat) * spinProjectionMatrix g :=
    (map_sub (mvfderiv SpinI spinProjectionMatrix g) l r).trans
      (congrArg₂ (fun U V : Mat => U - V) hL hR)
  have hX : X = l - r := injective_mvfderiv_spinProjectionMatrix g
    ((eq_sub_iff_add_eq.mpr hP).trans hY.symm)
  have hρL := spinLinearRepresentationDifferential_left_translation g
    (spinConnectionTangentLift A)
  have hρR := spinLinearRepresentationDifferential_right_translation g
    (spinConnectionTangentLift B)
  have hρY := (map_sub (mvfderiv SpinI ρ g) l r).trans
    (congrArg₂ (fun U V : S →L[ℂ] S => U - V) hρL hρR)
  exact eq_sub_iff_add_eq.mp ((congrArg (mvfderiv SpinI ρ g) hX).trans hρY)

end Smoothability
