/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinProjectionDifferential

/-! # Translation laws for the actual ambient Spin projection differential

Both identities use the original canonical Spin range and its tangent spaces.
The displayed tangent transports are solely along multiplication by the identity.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
open TauCeti TauCeti.CliffordAlgebra

namespace Smoothability

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "Q₄" => realCliffordForm 4 0
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)

/-- Left translation differentiates to left multiplication by the original projection
matrix, after the actual identity-point tangent transport. -/
theorem mvfderiv_spinProjectionMatrix_left_translation
    (g : SpinRange) (v : TangentSpace SpinI (1 : SpinRange)) :
    mvfderiv SpinI spinProjectionMatrix g
      (Eq.ndrec (motive := fun z => TangentSpace SpinI z)
        (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange) v)
        (mul_one g)) =
      spinProjectionMatrix g * mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) v := by
  let L : Mat →L[ℝ] Mat :=
    ContinuousLinearMap.mul ℝ Mat (spinProjectionMatrix g)
  have hmul : spinProjectionMatrix ∘ (fun h : SpinRange => g * h) = L ∘ spinProjectionMatrix := by
    funext h
    exact spinProjectionMatrix_mul g h
  have hp : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (g * 1) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have hp₁ : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (1 : SpinRange) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt SpinI SpinI
      (fun h : SpinRange => g * h) (1 : SpinRange) :=
    (contMDiff_mul_left : ContMDiff SpinI SpinI ∞
      (fun h : SpinRange => g * h)).mdifferentiableAt (by simp)
  have hf := mfderiv_congr (I := SpinI) (I' := 𝓘(ℝ, Mat))
    (x := (1 : SpinRange)) hmul
  have hl := (hp.hasMFDerivAt.comp (1 : SpinRange) ht.hasMFDerivAt).mfderiv
  have hr := (L.hasMFDerivAt.comp (1 : SpinRange) hp₁.hasMFDerivAt).mfderiv
  have hd := hl.symm.trans (hf.trans hr)
  have he : mvfderiv SpinI spinProjectionMatrix (g * 1)
      (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange) v) =
        spinProjectionMatrix g * mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) v := by
    exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] Mat =>
      T v) hd
  have htransport (z : SpinRange) (hz : g * 1 = z) :
      mvfderiv SpinI spinProjectionMatrix z
        (Eq.ndrec (motive := fun y => TangentSpace SpinI y)
          (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange) v) hz) =
        spinProjectionMatrix g * mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) v := by
    subst z
    exact he
  exact htransport g (mul_one g)

/-- Right translation differentiates to right multiplication by the original projection
matrix, after the actual identity-point tangent transport. -/
theorem mvfderiv_spinProjectionMatrix_right_translation
    (g : SpinRange) (v : TangentSpace SpinI (1 : SpinRange)) :
    mvfderiv SpinI spinProjectionMatrix g
      (Eq.ndrec (motive := fun z => TangentSpace SpinI z)
        (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange) v)
        (one_mul g)) =
      mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) v * spinProjectionMatrix g := by
  let L : Mat →L[ℝ] Mat :=
    (ContinuousLinearMap.mul ℝ Mat).flip (spinProjectionMatrix g)
  have hmul : spinProjectionMatrix ∘ (fun h : SpinRange => h * g) = L ∘ spinProjectionMatrix := by
    funext h
    exact spinProjectionMatrix_mul h g
  have hp : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (1 * g) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have hp₁ : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (1 : SpinRange) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt SpinI SpinI
      (fun h : SpinRange => h * g) (1 : SpinRange) :=
    (contMDiff_mul_right : ContMDiff SpinI SpinI ∞
      (fun h : SpinRange => h * g)).mdifferentiableAt (by simp)
  have hf := mfderiv_congr (I := SpinI) (I' := 𝓘(ℝ, Mat))
    (x := (1 : SpinRange)) hmul
  have hl := (hp.hasMFDerivAt.comp (1 : SpinRange) ht.hasMFDerivAt).mfderiv
  have hr := (L.hasMFDerivAt.comp (1 : SpinRange) hp₁.hasMFDerivAt).mfderiv
  have hd := hl.symm.trans (hf.trans hr)
  have he : mvfderiv SpinI spinProjectionMatrix (1 * g)
      (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange) v) =
        mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) v * spinProjectionMatrix g := by
    exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] Mat =>
      T v) hd
  have htransport (z : SpinRange) (hz : 1 * g = z) :
      mvfderiv SpinI spinProjectionMatrix z
        (Eq.ndrec (motive := fun y => TangentSpace SpinI y)
          (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange) v) hz) =
        mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) v * spinProjectionMatrix g := by
    subst z
    exact he
  exact htransport g (one_mul g)

end Smoothability
