/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinBundleFrames

/-! # Continuous actual tangent frames on the Kummer Spin bundle -/

public section
noncomputable section
open Bundle Set TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)

/-- In an original tangent chart the projected frame is the actual local Spin vector action. -/
theorem surfaceSpinBundleFrame_coordinates (a : Surface)
    (p : surfaceSpinBundleCore.TotalSpace)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : Fin 4 → ℝ) :
    surfaceTangentSpinCoordinates a p.proj hp
      (surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p) v) =
        (surfaceSpinBundleCore.localTriv a p).2 • v := by
  rw [surfaceSpinBundleProjection_frame]
  let hx := mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) p.proj
  have he := surfaceTangentSpinTransition_projection p.proj a p.proj hx hp
    ((surfaceTangentSpinCoordinates p.proj p.proj hx).symm
      ((id (α := SpinFour) p.2) • v))
  rw [LinearEquiv.apply_symm_apply] at he
  rw [← he, spinFourProjection_apply, ← mul_smul,
    FiberBundleCore.localTriv_apply, surfaceSpinBundleCore_indexAt]
  exact congrArg (fun s : SpinFour => s • v)
    (surfaceSpinBundleCore_coordChange p.proj a p.proj hx hp (id (α := SpinFour) p.2)).symm

/-- The projected Spin frame is the original local tangent-frame reconstruction. -/
theorem surfaceSpinBundleFrame_eq_frameVector (a : Surface)
    (p : surfaceSpinBundleCore.TotalSpace)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : Fin 4 → ℝ) :
    surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p) v =
      surfaceTangentFrameVector a p.proj
        (spinFourComplexCoordinates ((surfaceSpinBundleCore.localTriv a p).2 • v)) := by
  apply (surfaceTangentSpinCoordinates a p.proj hp).injective
  rw [surfaceSpinBundleFrame_coordinates a p hp v, surfaceTangentFrameVector_eq a p.proj hp]
  change _ = spinFourComplexCoordinates.symm
    ((surfaceTangentPositiveVolumeBasis a p.proj hp).equivFun
      ((surfaceTangentPositiveVolumeBasis a p.proj hp).equivFun.symm _))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- Evaluation of the projected Spin frame is jointly continuous in the bundle point and vector. -/
theorem surfaceSpinBundleFrame_continuous :
    Continuous (fun p : surfaceSpinBundleCore.TotalSpace × (Fin 4 → ℝ) =>
      (⟨p.1.proj, surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p.1) p.2⟩ :
        TangentBundle IC Surface)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := p.1.proj
  let U := (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet
  let S : Set (surfaceSpinBundleCore.TotalSpace × (Fin 4 → ℝ)) := {q | q.1.proj ∈ U}
  have hb : Continuous (fun q : surfaceSpinBundleCore.TotalSpace × (Fin 4 → ℝ) =>
      q.1.proj) := surfaceSpinBundleCore.continuous_proj.comp continuous_fst
  have hS : IsOpen S := (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).open_baseSet.preimage hb
  have hp : p ∈ S := mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC) a
  have hc : ContinuousOn (fun q : surfaceSpinBundleCore.TotalSpace × (Fin 4 → ℝ) =>
      (surfaceSpinBundleCore.localTriv a q.1).2) S := by
    apply ((surfaceSpinBundleCore.localTriv a).continuousOn.comp
      continuous_fst.continuousOn ?_).snd
    intro q hq
    change q.1.proj ∈ surfaceSpinBundleCore.baseSet a
    rwa [surfaceSpinBundleCore_baseSet]
  have ha := (CliffordAlgebra.continuous_spinVectorAction (realCliffordForm 4 0)).comp_continuousOn
    (hc.prodMk continuous_snd.continuousOn)
  have hz := spinFourComplexCoordinatesContinuousLinearEquiv.continuous.comp_continuousOn ha
  have hv := (surfaceTangentFrameVector_continuousOn a).comp
    (hb.continuousOn.prodMk hz) (fun q (hq : q ∈ S) => ⟨hq, mem_univ _⟩)
  have he : ContinuousOn (fun q : surfaceSpinBundleCore.TotalSpace × (Fin 4 → ℝ) =>
      (⟨q.1.proj, surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection q.1) q.2⟩ :
        TangentBundle IC Surface)) S := by
    apply hv.congr
    intro q hq
    change (⟨q.1.proj, surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection q.1) q.2⟩ :
      TangentBundle IC Surface) = ⟨q.1.proj,
        surfaceTangentFrameVector a q.1.proj (spinFourComplexCoordinates
          (CliffordAlgebra.spinVectorAction (realCliffordForm 4 0)
            (surfaceSpinBundleCore.localTriv a q.1).2 q.2))⟩
    rw [surfaceSpinBundleFrame_eq_frameVector a q.1 hq q.2,
      CliffordAlgebra.spinGroup_smul_apply]
  exact he.continuousAt (hS.mem_nhds hp)

/-- Evaluation of an actual orthogonal frame is jointly continuous on its original bundle. -/
theorem surfaceOrthogonalBundleFrame_continuous :
    Continuous (fun p : surfaceSpecialOrthogonalBundleCore.TotalSpace × (Fin 4 → ℝ) =>
      (⟨p.1.proj, surfaceOrthogonalBundleFrame p.1 p.2⟩ : TangentBundle IC Surface)) := by
  have ho := surfaceSpinBundleProjection_isCoveringMap.isOpenMap.prodMap
    (IsOpenMap.id (X := Fin 4 → ℝ))
  have hc := surfaceSpinBundleProjection.continuous.prodMap
    (continuous_id (X := Fin 4 → ℝ))
  have hs := surfaceSpinBundleProjection_surjective.prodMap
    (Function.surjective_id (α := Fin 4 → ℝ))
  apply (ho.isQuotientMap hc hs).continuous_iff.mpr
  apply surfaceSpinBundleFrame_continuous.congr
  intro p
  change (⟨p.1.proj, surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p.1) p.2⟩ :
    TangentBundle IC Surface) =
      ⟨(surfaceSpinBundleProjection p.1).proj,
        surfaceOrthogonalBundleFrame (surfaceSpinBundleProjection p.1) p.2⟩
  congr 1
  exact (surfaceSpinBundleProjection_proj p.1).symm

/-- The same frame is an actual frame of the tangent bundle of the original real atlas. -/
@[expose] def surfaceRealOrthogonalBundleFrame
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] TangentSpace IR p.proj :=
  (surfaceOrthogonalBundleFrame p).toLinearEquiv.trans
    (complexTangentRealification p.proj).toLinearEquiv

/-- The real frame agrees with the original complex-to-real tangent identification. -/
theorem surfaceRealOrthogonalBundleFrame_apply
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) (v : Fin 4 → ℝ) :
    surfaceRealOrthogonalBundleFrame p v =
      complexTangentRealification p.proj (surfaceOrthogonalBundleFrame p v) := rfl

/-- The real tangent frame is jointly continuous with the original real tangent topology. -/
theorem surfaceRealOrthogonalBundleFrame_continuous :
    Continuous (fun p : surfaceSpecialOrthogonalBundleCore.TotalSpace × (Fin 4 → ℝ) =>
      (⟨p.1.proj, surfaceRealOrthogonalBundleFrame p.1 p.2⟩ : TangentBundle IR Surface)) :=
  complexTangentRealificationHomeomorph.continuous.comp surfaceOrthogonalBundleFrame_continuous

/-- Its real tangent coordinates agree with every original orthogonal-bundle chart. -/
theorem surfaceRealOrthogonalBundleFrame_coordinates (a : Surface)
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (v : Fin 4 → ℝ) :
    surfaceRealTangentSpinCoordinates a p.proj hp (surfaceRealOrthogonalBundleFrame p v) =
      (((surfaceSpecialOrthogonalBundleCore.localTriv a p).2 :
        TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :
          (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v := by
  change surfaceTangentSpinCoordinates a p.proj hp
    ((complexTangentRealification p.proj).symm
      (complexTangentRealification p.proj (surfaceOrthogonalBundleFrame p v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact surfaceOrthogonalBundleFrame_coordinates a p hp v

end Smoothability.Kummer
