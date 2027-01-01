/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Orientation.Basic

/-! # Oriented isometries of quadratic spaces

The special orthogonal group parametrizes all isometric frames in the orientation component
of a specified reference frame. The component uses Mathlib's actual orientation rays.
-/

public section
noncomputable section

namespace Smoothability
variable {ι R V W : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  [AddCommGroup W] [Module R W]
  {Q : QuadraticForm R V} {P : QuadraticForm R W}

/-- A special orthogonal transformation preserves every orientation of its vector space. -/
theorem specialOrthogonalGroup_preserves_orientation
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q)
    (o : Orientation R V ι) (hι : Fintype.card ι = Module.finrank R V) :
    Orientation.map _ (g : V ≃ₗ[R] V) o = o := by
  apply (Orientation.map_eq_iff_det_pos o _ hι).mpr
  rw [← LinearEquiv.coe_det, TauCeti.QuadraticMap.det_coe_specialOrthogonalGroup]
  exact zero_lt_one

/-- For a nondegenerate quadratic space, an orthogonal map is special exactly when it
preserves the specified orientation. -/
theorem orthogonalGroup_mem_special_iff_orientation (hQ : Q.Nondegenerate)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q)
    (o : Orientation R V ι) (hι : Fintype.card ι = Module.finrank R V) :
    (g : V ≃ₗ[R] V) ∈ TauCeti.QuadraticMap.specialOrthogonalGroup Q ↔
      Orientation.map _ (g : V ≃ₗ[R] V) o = o := by
  constructor
  · intro hg
    exact specialOrthogonalGroup_preserves_orientation (Q := Q)
      (⟨g.val, hg⟩ : TauCeti.QuadraticMap.specialOrthogonalGroup Q) o hι
  · intro ho
    let _ : Invertible (2 : R) := invertibleOfNonzero (two_ne_zero : (2 : R) ≠ 0)
    have hs := TauCeti.QuadraticMap.orthogonalDet_sq
      ((QuadraticMap.nondegenerate_polar_iff.mpr hQ).1) g
    have hs' : (LinearEquiv.det g.val : R) ^ 2 = 1 := by
      simpa only [QuadraticMap.orthogonalDet_apply, Units.val_pow_eq_pow_val,
        Units.val_one] using congrArg Units.val hs
    have hp := (Orientation.map_eq_iff_det_pos o g.val hι).mp ho
    rw [← LinearEquiv.coe_det] at hp
    have hd : LinearEquiv.det g.val = 1 := by
      apply Units.ext
      rcases sq_eq_one_iff.mp hs' with hd | hd
      · exact hd
      · rw [hd] at hp
        exact False.elim ((not_lt_of_ge (le_of_lt (neg_one_lt_zero : (-1 : R) < 0))) hp)
    exact TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr ⟨g.property, hd⟩

/-- A reference isometry identifies the special orthogonal group with all isometries
carrying the same source orientation to the same target orientation. -/
@[expose] def specialOrthogonalGroupEquivOrientedIsometry (hQ : Q.Nondegenerate)
    (e : Q.IsometryEquiv P) (o : Orientation R V ι) (hι : Fintype.card ι = Module.finrank R V) :
    TauCeti.QuadraticMap.specialOrthogonalGroup Q ≃
      {f : Q.IsometryEquiv P // Orientation.map _ f.toLinearEquiv o =
        Orientation.map _ e.toLinearEquiv o} where
  toFun g := ⟨{ toLinearEquiv := g.val.trans e.toLinearEquiv
                map_app' := fun v => (e.map_app (g.val v)).trans
                  (TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
                    (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup Q g.2) v) }, by
      rw [Orientation.map_trans, specialOrthogonalGroup_preserves_orientation g o hι]⟩
  invFun f := ⟨(f.1.trans e.symm).toLinearEquiv, by
    let g : TauCeti.QuadraticMap.orthogonalGroup Q :=
      ⟨(f.1.trans e.symm).toLinearEquiv,
        TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr (f.1.trans e.symm).map_app⟩
    have hg : Orientation.map _ g.val o = o := by
      change Orientation.map _ (f.1.toLinearEquiv.trans e.toLinearEquiv.symm) o = o
      rw [Orientation.map_trans, f.2, ← Orientation.map_symm, Equiv.symm_apply_apply]
    exact (orthogonalGroup_mem_special_iff_orientation hQ g o hι).mpr hg⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    exact e.symm_apply_apply ((g : V ≃ₗ[R] V) v)
  right_inv f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    exact e.apply_symm_apply (f.1 v)

/-- The parametrized oriented frame is the reference frame after the original group action. -/
theorem specialOrthogonalGroupEquivOrientedIsometry_apply (hQ : Q.Nondegenerate)
    (e : Q.IsometryEquiv P) (o : Orientation R V ι) (hι : Fintype.card ι = Module.finrank R V)
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) (v : V) :
    (specialOrthogonalGroupEquivOrientedIsometry hQ e o hι g).1 v =
      e ((g : V ≃ₗ[R] V) v) := rfl

/-- The inverse reads a frame using the inverse of the same reference isometry. -/
theorem specialOrthogonalGroupEquivOrientedIsometry_symm_apply (hQ : Q.Nondegenerate)
    (e : Q.IsometryEquiv P) (o : Orientation R V ι) (hι : Fintype.card ι = Module.finrank R V)
    (f : {f : Q.IsometryEquiv P // Orientation.map _ f.toLinearEquiv o =
      Orientation.map _ e.toLinearEquiv o}) (v : V) :
    (((specialOrthogonalGroupEquivOrientedIsometry hQ e o hι).symm f :
      TauCeti.QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[R] V) v = e.symm (f.1 v) := rfl

end Smoothability
