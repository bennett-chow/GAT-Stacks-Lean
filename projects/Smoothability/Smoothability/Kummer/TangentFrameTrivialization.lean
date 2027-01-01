/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.SpinTangentCocycle

/-! # The topology of the positive-volume Kummer tangent frames

These frames give genuine local homeomorphisms of the original tangent total space.
Both coordinate maps and their inverse linear combinations are continuous in the original topology.
-/

public section
noncomputable section
open Bundle Set
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)

/-- Coordinates of an original tangent vector against the positive-volume orthonormal frame. -/
@[expose] def surfaceTangentFrameCoordinates (a : Surface) (p : TangentBundle IC Surface) :
    Fin 2 → ℂ :=
  fun i => (surfaceTangentHermitianCore p.proj).inner
    (surfaceTangentPositiveVolumeFrame a i p.proj) p.2

/-- On its original domain the explicit pairing is the actual basis-coordinate equivalence. -/
theorem surfaceTangentFrameCoordinates_eq (a : Surface) (p : TangentBundle IC Surface)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceTangentFrameCoordinates a p =
      (surfaceTangentPositiveVolumeBasis a p.proj hp).equivFun p.2 := by
  ext i
  rw [Module.Basis.equivFun_apply, hermitianBasis_repr (surfaceTangentHermitianCore p.proj) _
    (surfaceTangentPositiveVolumeBasis_inner a p.proj hp)]
  rw [surfaceTangentFrameCoordinates, surfaceTangentPositiveVolumeFrame_eq_basis a p.proj hp]

/-- The original total-space coordinate map is continuous on its entire chart domain. -/
theorem surfaceTangentFrameCoordinates_continuousOn (a : Surface) :
    ContinuousOn (surfaceTangentFrameCoordinates a)
      {p : TangentBundle IC Surface |
        p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet} := by
  apply continuousOn_pi.mpr
  intro i
  exact surfaceTangentHermitianCore_continuousOn_eval_over
    (FiberBundle.continuous_proj (ℂ × ℂ) (TangentSpace IC)).continuousOn _ _
    ((surfaceTangentPositiveVolumeFrame_continuousOn a i).comp
      (FiberBundle.continuous_proj (ℂ × ℂ) (TangentSpace IC)).continuousOn (fun _ h => h))
    continuousOn_id

/-- The inverse coordinate formula is the actual linear combination of tangent-frame vectors. -/
@[expose] def surfaceTangentFrameVector (a x : Surface) (z : Fin 2 → ℂ) : TangentSpace IC x :=
  z 0 • surfaceTangentPositiveVolumeFrame a 0 x +
    z 1 • surfaceTangentPositiveVolumeFrame a 1 x

/-- The inverse formula is precisely the inverse basis-coordinate equivalence. -/
theorem surfaceTangentFrameVector_eq (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (z : Fin 2 → ℂ) :
    surfaceTangentFrameVector a x z =
      (surfaceTangentPositiveVolumeBasis a x hx).equivFun.symm z := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp only [surfaceTangentFrameVector, surfaceTangentPositiveVolumeFrame_eq_basis a x hx]

/-- Reconstructing a vector from its positive-volume orthonormal coordinates recovers it. -/
theorem surfaceTangentFrameVector_coordinates (a : Surface) (p : TangentBundle IC Surface)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceTangentFrameVector a p.proj (surfaceTangentFrameCoordinates a p) = p.2 := by
  rw [surfaceTangentFrameVector_eq a p.proj hp, surfaceTangentFrameCoordinates_eq a p hp,
    LinearEquiv.symm_apply_apply]

/-- Coordinates of the inverse linear combination recover the original coefficient vector. -/
theorem surfaceTangentFrameCoordinates_vector (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (z : Fin 2 → ℂ) :
    surfaceTangentFrameCoordinates a ⟨x, surfaceTangentFrameVector a x z⟩ = z := by
  rw [surfaceTangentFrameCoordinates_eq a _ hx, surfaceTangentFrameVector_eq a x hx,
    LinearEquiv.apply_symm_apply]

/-- The inverse coordinate formula varies continuously with both base point and coefficients. -/
theorem surfaceTangentFrameVector_continuousOn (a : Surface) :
    ContinuousOn (fun p : Surface × (Fin 2 → ℂ) =>
      TotalSpace.mk' (ℂ × ℂ) p.1 (surfaceTangentFrameVector a p.1 p.2))
      ((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet ×ˢ univ) := by
  apply continuousOn_add_bundle (𝕜 := ℂ)
  · exact continuousOn_smul_bundle ((continuous_apply 0).comp continuous_snd).continuousOn
      ((surfaceTangentPositiveVolumeFrame_continuousOn a 0).comp continuous_fst.continuousOn
        (fun _ h => h.1))
  · exact continuousOn_smul_bundle ((continuous_apply 1).comp continuous_snd).continuousOn
      ((surfaceTangentPositiveVolumeFrame_continuousOn a 1).comp continuous_fst.continuousOn
        (fun _ h => h.1))

/-- The positive-volume orthonormal frame is a genuine local trivialization of the original
Kummer tangent total space, with the original topology on both sides. -/
@[expose] def surfaceTangentFrameHomeomorph (a : Surface) :
    {p : TangentBundle IC Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet} ≃ₜ
    ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) × (Fin 2 → ℂ) where
  toFun p := (⟨p.1.proj, p.2⟩, surfaceTangentFrameCoordinates a p.1)
  invFun p := ⟨⟨p.1, surfaceTangentFrameVector a p.1 p.2⟩, p.1.2⟩
  left_inv p := by
    apply Subtype.ext
    change (⟨p.1.proj, surfaceTangentFrameVector a p.1.proj
      (surfaceTangentFrameCoordinates a p.1)⟩ : TangentBundle IC Surface) = p.1
    rw [surfaceTangentFrameVector_coordinates a p.1 p.2]
  right_inv p := by
    apply Prod.ext
    · rfl
    · exact surfaceTangentFrameCoordinates_vector a p.1 p.1.2 p.2
  continuous_toFun :=
    (((FiberBundle.continuous_proj (ℂ × ℂ) (TangentSpace IC)).comp
      continuous_subtype_val).subtype_mk _).prodMk
        (surfaceTangentFrameCoordinates_continuousOn a).domRestrict
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (surfaceTangentFrameVector_continuousOn a).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, mem_univ _⟩)

/-- The frame homeomorphism preserves the original base point. -/
theorem surfaceTangentFrameHomeomorph_proj (a : Surface)
    (p : {p : TangentBundle IC Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet}) :
    ((surfaceTangentFrameHomeomorph a p).1 : Surface) = p.1.proj := rfl

/-- The frame homeomorphism uses the explicit Hermitian coordinates. -/
theorem surfaceTangentFrameHomeomorph_coordinates (a : Surface)
    (p : {p : TangentBundle IC Surface //
      p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet}) :
    (surfaceTangentFrameHomeomorph a p).2 = surfaceTangentFrameCoordinates a p.1 := rfl

/-- The inverse frame homeomorphism uses the actual linear combination of frame vectors. -/
theorem surfaceTangentFrameHomeomorph_symm_vector (a : Surface)
    (p : ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) × (Fin 2 → ℂ)) :
    ((surfaceTangentFrameHomeomorph a).symm p).1.2 =
      surfaceTangentFrameVector a p.1 p.2 := rfl

end Smoothability.Kummer
