/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinBundle

/-! # Actual tangent frames carried by the projected Spin bundle -/

public section
noncomputable section
open Bundle Set TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "SOFour" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

/-- A point of the projected group bundle gives an actual isometric tangent frame. -/
@[expose] def surfaceOrthogonalBundleFrame (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    (realCliffordForm 4 0).IsometryEquiv
      (surfaceTangentComplexInvariantMetric.inner p.proj).toBilinForm.toQuadraticMap :=
  { toLinearEquiv := (id (α := SOFour) p.2 : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).trans
      (surfaceTangentSpinCoordinates p.proj p.proj
        (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) p.proj)).symm
    map_app' := by
      intro v
      let q : SOFour := p.2
      let hx := mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) p.proj
      have hm := surfaceTangentSpinCoordinates_metric p.proj p.proj hx
        ((surfaceTangentSpinCoordinates p.proj p.proj hx).symm
          ((q : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v))
      rw [LinearEquiv.apply_symm_apply] at hm
      exact hm.symm.trans (TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
        (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup
          (realCliffordForm 4 0) q.property) v) }

/-- The frame uses the actual SO(4) element and the original tangent-coordinate inverse. -/
theorem surfaceOrthogonalBundleFrame_apply (p : surfaceSpecialOrthogonalBundleCore.TotalSpace)
    (v : Fin 4 → ℝ) :
    surfaceOrthogonalBundleFrame p v =
      (surfaceTangentSpinCoordinates p.proj p.proj
        (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) p.proj)).symm
          ((id (α := SOFour) p.2 : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v) := rfl

/-- The frame preserves the original positive tangent metric on every vector. -/
theorem surfaceOrthogonalBundleFrame_metric (p : surfaceSpecialOrthogonalBundleCore.TotalSpace)
    (v : Fin 4 → ℝ) :
    surfaceTangentComplexInvariantMetric.inner p.proj
      (surfaceOrthogonalBundleFrame p v) (surfaceOrthogonalBundleFrame p v) =
        realCliffordForm 4 0 v :=
  (surfaceOrthogonalBundleFrame p).map_app v

/-- Every original chart reads this frame as exactly its group-bundle coordinate. -/
theorem surfaceOrthogonalBundleFrame_coordinates (a : Surface)
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : Fin 4 → ℝ) :
    surfaceTangentSpinCoordinates a p.proj hp (surfaceOrthogonalBundleFrame p v) =
      (((surfaceSpecialOrthogonalBundleCore.localTriv a p).2 : SOFour) :
        (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v := by
  let hx := mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) p.proj
  have he := surfaceTangentSpinTransition_projection p.proj a p.proj hx hp
    (surfaceOrthogonalBundleFrame p v)
  rw [surfaceOrthogonalBundleFrame_apply, LinearEquiv.apply_symm_apply] at he
  rw [surfaceOrthogonalBundleFrame_apply, ← he, FiberBundleCore.localTriv_apply,
    surfaceSpecialOrthogonalBundleCore_indexAt]
  exact congrArg (fun q : SOFour => (q : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v)
    (surfaceSpecialOrthogonalBundleCore_coordChange p.proj a p.proj hx hp
      (id (α := SOFour) p.2)).symm

/-- The frame attached to a Spin point is the actual projected Clifford action in tangent space. -/
theorem surfaceSpinBundleProjection_frame (p : surfaceSpinBundleCore.TotalSpace)
    (v : Fin 4 → ℝ) :
    surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p) v =
      (surfaceTangentSpinCoordinates p.proj p.proj
        (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) p.proj)).symm
          ((id (α := spinGroup (realCliffordForm 4 0)) p.2) • v) := by
  rw [surfaceOrthogonalBundleFrame_apply, surfaceSpinBundleProjection_snd,
    surfaceSpinBundleProjection_proj]
  congr 1
  exact spinFourProjection_apply (id (α := spinGroup (realCliffordForm 4 0)) p.2) v

/-- The actual tangent frame projection intertwines the right Spin action and vector action. -/
theorem surfaceSpinBundleProjection_frame_rightTranslation
    (p : surfaceSpinBundleCore.TotalSpace) (s : spinGroup (realCliffordForm 4 0))
    (v : Fin 4 → ℝ) :
    surfaceOrthogonalBundleFrame
      (surfaceSpinBundleProjection (surfaceSpinBundleRightTranslation s p)) v =
        surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p) (s • v) := by
  rw [surfaceSpinBundleProjection_frame, surfaceSpinBundleProjection_frame]
  rw [surfaceSpinBundleRightTranslation_snd, surfaceSpinBundleRightTranslation_proj]
  exact congrArg (surfaceTangentSpinCoordinates p.proj p.proj _).symm (mul_smul _ _ _)

end Smoothability.Kummer
