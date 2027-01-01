/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentPositiveVolumeFrame
public import Mathlib.Topology.Instances.Matrix

/-! # The actual special-unitary Kummer tangent cocycle

Every entry is the Hermitian pairing of the actual positive-volume orthonormal tangent frames.
The matrix is their actual coordinate change, is continuous on the original overlap, lies in
SU(2), and satisfies the original bundle cocycle law.
-/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff Matrix

namespace Smoothability.Kummer

local notation "IC" => 𝓘(ℂ, ℂ × ℂ)

/-- The actual coordinate transition from the frame at `a` to the frame at `b`. -/
@[expose] def surfaceTangentUnitaryTransition (a b x : Surface) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (surfaceTangentHermitianCore x).inner
    (surfaceTangentPositiveVolumeFrame b i x) (surfaceTangentPositiveVolumeFrame a j x)

/-- The entry formula gives exactly the change between the actual tangent bases. -/
theorem surfaceTangentUnitaryTransition_eq (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    surfaceTangentUnitaryTransition a b x =
      (surfaceTangentPositiveVolumeBasis b x hb).toMatrix
        (surfaceTangentPositiveVolumeBasis a x ha) := by
  ext i j
  rw [Module.Basis.toMatrix_apply,
    hermitianBasis_repr (surfaceTangentHermitianCore x) _
      (surfaceTangentPositiveVolumeBasis_inner b x hb)]
  simp only [surfaceTangentUnitaryTransition, surfaceTangentPositiveVolumeFrame_eq_basis a x ha,
    surfaceTangentPositiveVolumeFrame_eq_basis b x hb]

/-- The transition is unitary for the actual Hermitian metric. -/
theorem surfaceTangentUnitaryTransition_mem_unitary (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    surfaceTangentUnitaryTransition a b x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [surfaceTangentUnitaryTransition_eq a b x ha hb]
  exact hermitianBasis_toMatrix_mem_unitary (surfaceTangentHermitianCore x) _ _
    (surfaceTangentPositiveVolumeBasis_inner b x hb)
    (surfaceTangentPositiveVolumeBasis_inner a x ha)

/-- Positive actual volume makes every unitary transition have determinant exactly one. -/
theorem surfaceTangentUnitaryTransition_det (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    (surfaceTangentUnitaryTransition a b x).det = 1 := by
  rw [surfaceTangentUnitaryTransition_eq a b x ha hb]
  exact surfaceTangentPositiveVolumeBasis_det a b x ha hb

/-- The actual matrix transitions depend continuously on the original overlap. -/
theorem surfaceTangentUnitaryTransition_continuousOn (a b : Surface) :
    ContinuousOn (surfaceTangentUnitaryTransition a b)
      ((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet ∩
        (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact surfaceTangentHermitianCore_continuousOn_eval _ _
    ((surfaceTangentPositiveVolumeFrame_continuousOn b i).mono inter_subset_right)
    ((surfaceTangentPositiveVolumeFrame_continuousOn a j).mono inter_subset_left)

/-- The transition acts by the actual coordinate change on every original tangent vector. -/
theorem surfaceTangentUnitaryTransition_mulVec_repr (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) (v : TangentSpace IC x) :
    surfaceTangentUnitaryTransition a b x *ᵥ (surfaceTangentPositiveVolumeBasis a x ha).repr v =
      (surfaceTangentPositiveVolumeBasis b x hb).repr v := by
  rw [surfaceTangentUnitaryTransition_eq a b x ha hb, Module.Basis.toMatrix_mulVec_repr]

/-- The transition of a chart to itself is the identity on its actual domain. -/
theorem surfaceTangentUnitaryTransition_self (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceTangentUnitaryTransition a a x = 1 := by
  rw [surfaceTangentUnitaryTransition_eq a a x hx hx, Module.Basis.toMatrix_self]

/-- The actual transitions obey the triple-overlap cocycle equation. -/
theorem surfaceTangentUnitaryTransition_mul (a b c x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (hc : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) c).baseSet) :
    surfaceTangentUnitaryTransition b c x * surfaceTangentUnitaryTransition a b x =
      surfaceTangentUnitaryTransition a c x := by
  rw [surfaceTangentUnitaryTransition_eq b c x hb hc,
    surfaceTangentUnitaryTransition_eq a b x ha hb,
    surfaceTangentUnitaryTransition_eq a c x ha hc, Module.Basis.toMatrix_mul_toMatrix]

/-- Reversing a transition gives its inverse on the original overlap. -/
theorem surfaceTangentUnitaryTransition_reverse_mul (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    surfaceTangentUnitaryTransition b a x * surfaceTangentUnitaryTransition a b x = 1 := by
  rw [surfaceTangentUnitaryTransition_mul a b a x ha hb ha,
    surfaceTangentUnitaryTransition_self a x ha]

/-- The actual tangent transition as an element of the standard special unitary group. -/
@[expose] def surfaceTangentSpecialUnitaryTransition (a b : Surface)
    (x : ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet ∩
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨surfaceTangentUnitaryTransition a b x,
    Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨surfaceTangentUnitaryTransition_mem_unitary a b x x.property.1 x.property.2,
        surfaceTangentUnitaryTransition_det a b x x.property.1 x.property.2⟩⟩

/-- The bundled SU(2) transitions are continuous on their original overlap subtype. -/
theorem surfaceTangentSpecialUnitaryTransition_continuous (a b : Surface) :
    Continuous (surfaceTangentSpecialUnitaryTransition a b) :=
  (surfaceTangentUnitaryTransition_continuousOn a b).domRestrict.subtype_mk _


/-- The bundled special-unitary matrix is exactly the actual frame-coordinate matrix. -/
theorem surfaceTangentSpecialUnitaryTransition_coe (a b : Surface)
    (x : ↥((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet ∩
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)) :
    (surfaceTangentSpecialUnitaryTransition a b x : Matrix (Fin 2) (Fin 2) ℂ) =
      surfaceTangentUnitaryTransition a b x := rfl

/-- The actual SU(2)-valued transitions satisfy the triple-overlap law in the group itself. -/
theorem surfaceTangentSpecialUnitaryTransition_mul (a b c x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (hc : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) c).baseSet) :
    surfaceTangentSpecialUnitaryTransition b c ⟨x, hb, hc⟩ *
      surfaceTangentSpecialUnitaryTransition a b ⟨x, ha, hb⟩ =
        surfaceTangentSpecialUnitaryTransition a c ⟨x, ha, hc⟩ := by
  apply Subtype.ext
  exact surfaceTangentUnitaryTransition_mul a b c x ha hb hc

/-- A chart's bundled transition to itself is the group identity. -/
theorem surfaceTangentSpecialUnitaryTransition_self (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceTangentSpecialUnitaryTransition a a ⟨x, hx, hx⟩ = 1 := by
  apply Subtype.ext
  exact surfaceTangentUnitaryTransition_self a x hx

/-- The reversed actual SU(2) transition is the group inverse. -/
theorem surfaceTangentSpecialUnitaryTransition_reverse (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) :
    surfaceTangentSpecialUnitaryTransition b a ⟨x, hb, ha⟩ =
      (surfaceTangentSpecialUnitaryTransition a b ⟨x, ha, hb⟩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [surfaceTangentSpecialUnitaryTransition_mul a b a x ha hb ha,
    surfaceTangentSpecialUnitaryTransition_self a x ha]

end Smoothability.Kummer
