/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexAlternatingLine

/-! # Complex rank-two frames normalized by an actual nonzero alternating covector -/

public section
noncomputable section

namespace Smoothability

/-- The coordinate rescaling as an operator, defined even when its coefficient is zero. -/
@[expose] def complexFirstCoordinateScaleMap (a : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (a • ContinuousLinearMap.id ℂ ℂ).prodMap (ContinuousLinearMap.id ℂ ℂ)

/-- Coordinate rescaling varies continuously in its complex coefficient. -/
theorem continuous_complexFirstCoordinateScaleMap : Continuous complexFirstCoordinateScaleMap :=
  Continuous.prod_mapL ℂ (continuous_id.smul continuous_const) continuous_const

/-- Rescale the first complex coordinate while retaining the second coordinate. -/
@[expose] def complexFirstCoordinateScale (a : ℂ) (ha : a ≠ 0) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun v := (a * v.1, v.2)
  invFun v := (a⁻¹ * v.1, v.2)
  left_inv v := by simp [ha]
  right_inv v := by simp [ha]
  map_add' v w := by ext <;> simp [mul_add]
  map_smul' c v := by ext <;> simp [mul_left_comm]
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk continuous_snd

/-- The operator and equivalence versions use the same coordinate rescaling. -/
theorem complexFirstCoordinateScale_toCLM (a : ℂ) (ha : a ≠ 0) :
    (complexFirstCoordinateScale a ha).toContinuousLinearMap =
      complexFirstCoordinateScaleMap a := rfl

/-- The inverse operator rescales the first coordinate by the inverse coefficient. -/
theorem complexFirstCoordinateScale_symm_toCLM (a : ℂ) (ha : a ≠ 0) :
    (complexFirstCoordinateScale a ha).symm.toContinuousLinearMap =
      complexFirstCoordinateScaleMap a⁻¹ := rfl

/-- Continuously varying nonzero first-coordinate scaling is a homeomorphism over the base. -/
@[expose] def complexCoordinateScaleHomeomorph {B : Type*} [TopologicalSpace B]
    (a : B → ℂ) (ha : ∀ x, a x ≠ 0) (haC : Continuous a) :
    (B × (ℂ × ℂ)) ≃ₜ (B × (ℂ × ℂ)) where
  toFun p := (p.1, (a p.1 * p.2.1, p.2.2))
  invFun p := (p.1, ((a p.1)⁻¹ * p.2.1, p.2.2))
  left_inv p := by simp [ha]
  right_inv p := by simp [ha]
  continuous_toFun := continuous_fst.prodMk
    (((haC.comp continuous_fst).mul continuous_snd.fst).prodMk continuous_snd.snd)
  continuous_invFun := continuous_fst.prodMk
    ((((haC.inv₀ ha).comp continuous_fst).mul continuous_snd.fst).prodMk continuous_snd.snd)

/-- This rescaling multiplies standard complex area by precisely its first-coordinate factor. -/
theorem complexFirstCoordinateScale_area (a : ℂ) (ha : a ≠ 0)
    (v : Fin 2 → ℂ × ℂ) :
    complexAreaAlternatingForm (complexFirstCoordinateScale a ha ∘ v) =
      a * complexAreaAlternatingForm v := by
  change (a * (v 0).1) * (v 1).2 - (v 0).2 * (a * (v 1).1) =
    a * ((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1)
  ring

/-- The original coordinate of a top alternating form reconstructs that form. -/
theorem complexAlternatingForm_eq_coordinate_smul (η : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) :
    η = complexAlternatingLineCoordinate η • complexAreaAlternatingForm :=
  (complexAlternatingLineEquiv.symm_apply_apply η).symm

/-- Standard complex area is the determinant covector of the original product basis. -/
theorem complexArea_toAlternatingMap :
    complexAreaAlternatingForm.toAlternatingMap = (Module.Basis.finTwoProd ℂ).det := by
  rw [complexAreaAlternatingForm.toAlternatingMap.eq_smul_basis_det
    (Module.Basis.finTwoProd ℂ)]
  rw [show complexAreaAlternatingForm.toAlternatingMap (Module.Basis.finTwoProd ℂ) = 1
    from complexAlternatingLineCoordinate_area, one_smul]

/-- An actual complex linear endomorphism changes standard area by its determinant. -/
theorem complexArea_linearMap (f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (v : Fin 2 → ℂ × ℂ) :
    complexAreaAlternatingForm (f ∘ v) = LinearMap.det f * complexAreaAlternatingForm v := by
  change complexAreaAlternatingForm.toAlternatingMap (f ∘ v) =
    LinearMap.det f * complexAreaAlternatingForm.toAlternatingMap v
  rw [complexArea_toAlternatingMap, Module.Basis.det_comp]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The actual volume coefficient in a specified original complex-linear fibre frame. -/
@[expose] def complexVolumeCoordinate (η : V [⋀^Fin 2]→L[ℂ] ℂ)
    (e : V ≃L[ℂ] (ℂ × ℂ)) : ℂ :=
  complexAlternatingLineCoordinate (η.compContinuousLinearMap e.symm.toContinuousLinearMap)

/-- A nonzero top covector has nonzero coefficient in every original invertible frame. -/
theorem complexVolumeCoordinate_ne_zero (η : V [⋀^Fin 2]→L[ℂ] ℂ) (hη : η ≠ 0)
    (e : V ≃L[ℂ] (ℂ × ℂ)) : complexVolumeCoordinate η e ≠ 0 := by
  intro h
  have he : η.compContinuousLinearMap e.symm.toContinuousLinearMap = 0 :=
    complexAlternatingLineCoordinate_injective (h.trans (map_zero _).symm)
  apply hη
  ext v
  have hv := congrArg (fun a => a (e ∘ v)) he
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] using hv

/-- Normalize an original complex frame by the actual volume coefficient. -/
@[expose] def complexVolumeFrame (η : V [⋀^Fin 2]→L[ℂ] ℂ) (hη : η ≠ 0)
    (e : V ≃L[ℂ] (ℂ × ℂ)) : V ≃L[ℂ] (ℂ × ℂ) :=
  e.trans (complexFirstCoordinateScale (complexVolumeCoordinate η e)
    (complexVolumeCoordinate_ne_zero η hη e))

/-- In the normalized frame, the original covector is standard complex area. -/
theorem complexVolumeFrame_area (η : V [⋀^Fin 2]→L[ℂ] ℂ) (hη : η ≠ 0)
    (e : V ≃L[ℂ] (ℂ × ℂ)) (v : Fin 2 → V) :
    complexAreaAlternatingForm (complexVolumeFrame η hη e ∘ v) = η v := by
  change complexAreaAlternatingForm
    (complexFirstCoordinateScale (complexVolumeCoordinate η e)
      (complexVolumeCoordinate_ne_zero η hη e) ∘ (e ∘ v)) = η v
  rw [complexFirstCoordinateScale_area]
  have he := congrArg (fun a => a (e ∘ v))
    (complexAlternatingForm_eq_coordinate_smul
      (η.compContinuousLinearMap e.symm.toContinuousLinearMap))
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, complexVolumeCoordinate] using he.symm

/-- Changes between any two normalized frames preserve the same actual complex area. -/
theorem complexVolumeFrame_transition_area (η : V [⋀^Fin 2]→L[ℂ] ℂ) (hη : η ≠ 0)
    (e f : V ≃L[ℂ] (ℂ × ℂ)) (v : Fin 2 → ℂ × ℂ) :
    complexAreaAlternatingForm
      (((complexVolumeFrame η hη e).symm.trans (complexVolumeFrame η hη f)) ∘ v) =
        complexAreaAlternatingForm v := by
  have hf := complexVolumeFrame_area η hη f ((complexVolumeFrame η hη e).symm ∘ v)
  have he := complexVolumeFrame_area η hη e ((complexVolumeFrame η hη e).symm ∘ v)
  simpa only [ContinuousLinearEquiv.trans_apply, Function.comp_def,
    ContinuousLinearEquiv.apply_symm_apply] using hf.trans he.symm

/-- The actual transition map between volume-normalized frames has determinant one. -/
theorem complexVolumeFrame_transition_det (η : V [⋀^Fin 2]→L[ℂ] ℂ) (hη : η ≠ 0)
    (e f : V ≃L[ℂ] (ℂ × ℂ)) :
    LinearMap.det (((complexVolumeFrame η hη e).symm.trans
      (complexVolumeFrame η hη f)).toLinearEquiv.toLinearMap) = 1 := by
  have h := complexVolumeFrame_transition_area η hη e f (Module.Basis.finTwoProd ℂ)
  let L := ((complexVolumeFrame η hη e).symm.trans
    (complexVolumeFrame η hη f)).toLinearEquiv.toLinearMap
  change complexAreaAlternatingForm (L ∘ (Module.Basis.finTwoProd ℂ)) =
    complexAreaAlternatingForm (Module.Basis.finTwoProd ℂ) at h
  rw [complexArea_linearMap, show complexAreaAlternatingForm (Module.Basis.finTwoProd ℂ) = 1
    from complexAlternatingLineCoordinate_area, mul_one] at h
  exact h

end Smoothability
