/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusSmooth
public import Smoothability.Kummer.ResolutionVolumeCoordinates
public import Smoothability.Topology.ComplexTwoFormDescent

/-! # The nowhere-zero holomorphic volume form on the original period torus -/

public section
noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)

/-- Translation preserves the original constant complex two-form. -/
theorem pullback_complexArea_translation (c : ℂ × ℂ) :
    ComplexTwoForm.pullback (fun x : ℂ × ℂ => x + c)
      (ComplexTwoForm.const complexAreaForm) = ComplexTwoForm.const complexAreaForm := by
  funext x
  ext v
  have hd : fderiv ℂ (fun z : ℂ × ℂ => z + c) x = ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
    (hasFDerivAt_id (𝕜 := ℂ) x).add_const c |>.fderiv
  rw [ComplexTwoForm.pullback_const_apply, hd]
  rfl

/-- Negation preserves complex area in complex dimension two. -/
theorem pullback_complexArea_negation :
    ComplexTwoForm.pullback (fun x : ℂ × ℂ => -x)
      (ComplexTwoForm.const complexAreaForm) = ComplexTwoForm.const complexAreaForm := by
  funext x
  ext v
  have hd : fderiv ℂ (fun z : ℂ × ℂ => -z) x = -ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
    (hasFDerivAt_id (𝕜 := ℂ) x).neg |>.fderiv
  rw [ComplexTwoForm.pullback_const_apply, hd]
  let w := fun i => NormedSpace.fromTangentSpace x (v i)
  change (-(w 0).1) * (-(w 1).2) - (-(w 0).2) * (-(w 1).1) =
    (w 0).1 * (w 1).2 - (w 0).2 * (w 1).1
  ring

/-- All actual lattice translates give the same transported tangent two-form. -/
theorem torusVolume_compatible :
    ComplexTwoForm.Compatible torusProjection isLocalDiffeomorph_torusProjection
      (ComplexTwoForm.const complexAreaForm) := by
  intro x y h
  let T : (ℂ × ℂ) → ℂ × ℂ := fun z => z + (y - x)
  have hTx : T x = y := by dsimp [T]; abel
  have hF : torusProjection ∘ T =ᶠ[𝓝 x] torusProjection :=
    Eventually.of_forall fun z => by
      change torusProjection (z + (y - x)) = torusProjection z
      rw [map_add, map_sub, h, sub_self, add_zero]
  have hTs : ContDiff ℂ ∞ T := contDiff_id.add contDiff_const
  have hT : MDifferentiableAt I I T x := hTs.contMDiff.mdifferentiableAt (by simp)
  exact ComplexTwoForm.pushAt_eq_of_local_comparison_at torusProjection
    isLocalDiffeomorph_torusProjection torusProjection isLocalDiffeomorph_torusProjection
    (ComplexTwoForm.const complexAreaForm) (ComplexTwoForm.const complexAreaForm) T x y hT hF
    (congrFun (pullback_complexArea_translation (y - x)) x) hTx h

/-- The actual torus volume form, descended through the original lattice projection. -/
@[expose] def torusVolumeForm : ComplexTwoForm Torus :=
  ComplexTwoForm.descend torusProjection isLocalDiffeomorph_torusProjection
    torusProjection_surjective (ComplexTwoForm.const complexAreaForm)

/-- Its pullback is precisely `dz₁ ∧ dz₂`, fixing the normalization. -/
theorem torusVolumeForm_pullback : ComplexTwoForm.pullback torusProjection torusVolumeForm =
    ComplexTwoForm.const complexAreaForm :=
  ComplexTwoForm.pullback_descend torusProjection isLocalDiffeomorph_torusProjection
    torusProjection_surjective _ torusVolume_compatible

/-- Holomorphicity is proved in the original complex torus atlas. -/
theorem torusVolumeForm_isHolomorphic : torusVolumeForm.IsHolomorphic :=
  ComplexTwoForm.isHolomorphic_descend torusProjection isLocalDiffeomorph_torusProjection
    torusProjection_surjective _ torusVolume_compatible
      (ComplexTwoForm.const_isHolomorphic complexAreaForm)

/-- The descended form is nonzero at every actual torus point. -/
theorem torusVolumeForm_ne_zero (x : Torus) : torusVolumeForm x ≠ 0 :=
  ComplexTwoForm.descend_ne_zero torusProjection isLocalDiffeomorph_torusProjection
    torusProjection_surjective _ torusVolume_compatible
      (ComplexTwoForm.const_ne_zero complexAreaForm complexAreaForm_ne_zero) x

end Smoothability.Kummer
