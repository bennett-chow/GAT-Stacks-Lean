/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-! # Direct and successive scalar extension of actual bilinear forms -/

public section

open scoped TensorProduct

namespace LinearMap.BilinForm

variable {R A K V : Type*} [CommRing R] [CommRing A] [CommRing K]
  [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
  [AddCommGroup V] [Module R V]

/-- Direct and successive scalar extension are isometric through the canonical tensor
cancellation equivalence. This works over the integers without inverting two. -/
def baseChangeTowerIsometry (B : LinearMap.BilinForm R V) :
    (B.baseChange K).IsometryEquiv ((B.baseChange A).baseChange K) where
  toLinearEquiv := (TensorProduct.AlgebraTensorModule.cancelBaseChange R A K K V).symm
  map_app' x y := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe]
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul a v =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul b w =>
        simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          baseChange_tmul, mul_one, smul_assoc, one_smul]

/-- The canonical isometry inserts an intermediate unit on pure tensors. -/
theorem baseChangeTowerIsometry_tmul (B : LinearMap.BilinForm R V) (k : K) (v : V) :
    baseChangeTowerIsometry (A := A) B (k ⊗ₜ[R] v) = k ⊗ₜ[A] (1 ⊗ₜ[R] v) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, baseChangeTowerIsometry]
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R A K k v

/-- A bilinear isometry preserves the associated quadratic forms. -/
def IsometryEquiv.toQuadraticMap {W : Type*} [AddCommGroup W] [Module R W]
    {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
    (e : B.IsometryEquiv C) : B.toQuadraticMap.IsometryEquiv C.toQuadraticMap where
  toLinearEquiv := e.toLinearEquiv
  map_app' x := by
    change C (e x) (e x) = B x x
    exact e.map_app x x

end LinearMap.BilinForm
