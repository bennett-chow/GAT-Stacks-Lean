/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! # The one-dimensional space of complex alternating two-covectors -/

public section
noncomputable section

namespace Smoothability

/-- Complex area on the standard two-dimensional complex vector space. -/
@[expose] def complexAreaAlternatingForm : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  cont := by fun_prop

/-- Evaluation on the standard ordered complex basis. -/
@[expose] def complexAlternatingLineCoordinate :
    ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) →ₗ[ℂ] ℂ where
  toFun η := η (Module.Basis.finTwoProd ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complex area is normalized to one on the original ordered coordinate basis. -/
theorem complexAlternatingLineCoordinate_area :
    complexAlternatingLineCoordinate complexAreaAlternatingForm = 1 := by
  change (Module.Basis.finTwoProd ℂ 0).1 * (Module.Basis.finTwoProd ℂ 1).2 -
    (Module.Basis.finTwoProd ℂ 0).2 * (Module.Basis.finTwoProd ℂ 1).1 = 1
  simp

/-- An alternating top-degree covector is determined by its value on the original basis. -/
theorem complexAlternatingLineCoordinate_injective :
    Function.Injective complexAlternatingLineCoordinate := by
  intro η θ h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [η.toAlternatingMap.eq_smul_basis_det (Module.Basis.finTwoProd ℂ),
    θ.toAlternatingMap.eq_smul_basis_det (Module.Basis.finTwoProd ℂ)]
  rw [show η.toAlternatingMap (Module.Basis.finTwoProd ℂ) =
    θ.toAlternatingMap (Module.Basis.finTwoProd ℂ) from h]

/-- The canonical-line model is continuously and complex-linearly the complex numbers. -/
@[expose] def complexAlternatingLineEquiv : ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) ≃L[ℂ] ℂ where
  toFun := complexAlternatingLineCoordinate
  invFun a := a • complexAreaAlternatingForm
  left_inv η := by
    apply complexAlternatingLineCoordinate_injective
    rw [map_smul, complexAlternatingLineCoordinate_area]
    exact mul_one _
  right_inv a := by
    rw [map_smul, complexAlternatingLineCoordinate_area]
    exact mul_one _
  map_add' := complexAlternatingLineCoordinate.map_add
  map_smul' := complexAlternatingLineCoordinate.map_smul
  continuous_toFun := (ContinuousAlternatingMap.uniformContinuous_eval_const _).continuous
  continuous_invFun := continuous_id.smul continuous_const

/-- The underlying real canonical-line model has real dimension two. -/
theorem complexAlternatingLine_finrank_real :
    Module.finrank ℝ ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) = 2 := by
  rw [(complexAlternatingLineEquiv.toLinearEquiv.restrictScalars ℝ).finrank_eq,
    Complex.finrank_real_complex]

end Smoothability
