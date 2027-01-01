/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionVolumeCoordinates
public import Smoothability.Kummer.ResolutionSmoothLifts
public import Smoothability.Topology.ComplexTwoFormGluing

/-! # A nowhere-zero holomorphic two-form on the actual local resolution -/

public section
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)

/-- The two original resolution parametrizations. -/
@[expose] def resolutionVolumeParam : Bool → (ℂ × ℂ) → Resolution
  | false => OpenGluing.left resolutionTransition
  | true => OpenGluing.right resolutionTransition

theorem resolutionVolumeParam_localDiffeomorph (b : Bool) :
    IsLocalDiffeomorph I I ∞ (resolutionVolumeParam b) := by
  cases b
  · exact isLocalDiffeomorph_resolutionLeft
  · exact isLocalDiffeomorph_resolutionRight

theorem resolutionVolumeParam_cover (y : Resolution) : ∃ b x, resolutionVolumeParam b x = y := by
  have h : y ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) :=
    (OpenGluing.range_left_union_range_right resolutionTransition).symm ▸ mem_univ y
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨false, x, hx⟩
  · exact ⟨true, x, hx⟩

/-- The normalized half-area forms on the two original charts. -/
@[expose] def resolutionVolumeLocal (b : Bool) : ComplexTwoForm (ℂ × ℂ) :=
  ComplexTwoForm.const ((if b then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) • complexAreaForm)

private theorem resolutionVolumeLocal_transition (b : Bool) (x : ℂ × ℂ) (hx : x.2 ≠ 0) :
    ComplexTwoForm.pullback resolutionCoordinateChange (resolutionVolumeLocal (!b)) x =
      resolutionVolumeLocal b x := by
  ext v
  let w := fun i => NormedSpace.fromTangentSpace x (v i)
  have he := congrArg (fun a : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ => a w)
    (complexAreaForm_resolutionCoordinateDerivative x hx)
  change complexAreaForm (fun i => resolutionCoordinateDerivative x (w i)) =
    -complexAreaForm w at he
  cases b <;>
    rw [resolutionVolumeLocal, ComplexTwoForm.pullback_const_apply,
      (hasFDerivAt_resolutionCoordinateChange x hx).fderiv] <;>
    change _ * complexAreaForm (fun i => resolutionCoordinateDerivative x (w i)) =
      _ * complexAreaForm w <;>
    rw [he] <;> norm_num <;> ring

private theorem resolutionVolumeParam_transition (b : Bool) (x : ℂ × ℂ) (hx : x.2 ≠ 0) :
    resolutionVolumeParam (!b) ∘ resolutionCoordinateChange =ᶠ[𝓝 x]
      resolutionVolumeParam b := by
  have hU : {z : ℂ × ℂ | z.2 ≠ 0} ∈ 𝓝 x :=
    resolutionOverlap.isOpen.mem_nhds hx
  filter_upwards [hU] with z hz
  cases b
  · exact (OpenGluing.left_overlap resolutionTransition ⟨z, hz⟩).symm
  · have h := OpenGluing.left_overlap resolutionTransition
      (resolutionTransition.symm ⟨z, hz⟩)
    rw [resolutionTransition.apply_symm_apply] at h
    exact h

/-- Compatibility is proved from the actual transition derivative and the actual gluing relation. -/
theorem resolutionVolume_compatible :
    ComplexTwoForm.FamilyCompatible resolutionVolumeParam resolutionVolumeParam_localDiffeomorph
      resolutionVolumeLocal := by
  intro b c x y h
  by_cases hbc : b = c
  · subst c
    have hxy : x = y := by
      cases b
      · exact (OpenGluing.isOpenEmbedding_left resolutionTransition).injective h
      · exact (OpenGluing.isOpenEmbedding_right resolutionTransition).injective h
    subst y
    rfl
  have hcb : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  have hx : x.2 ≠ 0 ∧ resolutionCoordinateChange x = y := by
    cases b
    · obtain ⟨z, rfl, rfl⟩ :=
        (OpenGluing.left_eq_right_iff resolutionTransition x y).mp h
      exact ⟨z.property, rfl⟩
    · obtain ⟨z, rfl, rfl⟩ :=
        (OpenGluing.left_eq_right_iff resolutionTransition y x).mp h.symm
      exact ⟨inv_ne_zero z.property,
        congrArg Subtype.val (resolutionTransition.symm_apply_apply z)⟩
  have hT : MDifferentiableAt I I resolutionCoordinateChange x :=
    (hasFDerivAt_resolutionCoordinateChange x hx.1).differentiableAt.mdifferentiableAt
  exact ComplexTwoForm.pushAt_eq_of_local_comparison_at
    (resolutionVolumeParam b) (resolutionVolumeParam_localDiffeomorph b)
    (resolutionVolumeParam (!b)) (resolutionVolumeParam_localDiffeomorph (!b))
    (resolutionVolumeLocal b) (resolutionVolumeLocal (!b)) resolutionCoordinateChange x y hT
    (resolutionVolumeParam_transition b x hx.1) (resolutionVolumeLocal_transition b x hx.1)
    hx.2 h

/-- The actual holomorphic two-form on the local resolution, including the exceptional line. -/
@[expose] def resolutionVolumeForm : ComplexTwoForm Resolution :=
  ComplexTwoForm.glue resolutionVolumeParam resolutionVolumeParam_localDiffeomorph
    resolutionVolumeParam_cover resolutionVolumeLocal

theorem resolutionVolumeForm_pullback (b : Bool) :
    ComplexTwoForm.pullback (resolutionVolumeParam b) resolutionVolumeForm =
      resolutionVolumeLocal b :=
  ComplexTwoForm.pullback_glue _ _ _ _ resolutionVolume_compatible b

theorem resolutionVolumeForm_isHolomorphic : resolutionVolumeForm.IsHolomorphic :=
  ComplexTwoForm.isHolomorphic_glue _ _ _ _ resolutionVolume_compatible
    (fun _ => ComplexTwoForm.const_isHolomorphic _)

theorem resolutionVolumeForm_ne_zero (x : Resolution) : resolutionVolumeForm x ≠ 0 := by
  apply ComplexTwoForm.glue_ne_zero _ _ _ _ resolutionVolume_compatible _ x
  intro b z
  apply ComplexTwoForm.const_ne_zero
  exact smul_ne_zero (by cases b <;> norm_num) complexAreaForm_ne_zero

end Smoothability.Kummer
