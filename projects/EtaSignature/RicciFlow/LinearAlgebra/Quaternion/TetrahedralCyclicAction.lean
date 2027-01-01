/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quotient.KernelTransport
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralSubdirectAction
import RicciFlow.LinearAlgebra.Quaternion.CentralCircleProduct

/-! # Actual tetrahedral subgroup actions at every positive cyclic left order

The representation and its effective quotient retain the supplied subgroup.
Finite instances for arbitrary subgroups are classical; they do not supply an
executable membership algorithm.
-/

namespace IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable (n : ℕ) [NeZero n]
  (H : Subgroup (Multiplicative (ZMod n) × BinaryTetrahedral.Group))

/-- The actual left cyclic and right tetrahedral matrices restricted to the subgroup. -/
noncomputable def tetrahedralCyclicRawAction : H →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction n BinaryTetrahedral.representation).comp H.subtype

/-- The effective group is the quotient by the actual matrix kernel. -/
abbrev TetrahedralCyclicEffective := H ⧸ (tetrahedralCyclicRawAction n H).ker

/-- The original matrices descended through their full kernel. -/
noncomputable def tetrahedralCyclicAction : TetrahedralCyclicEffective n H →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.kerLift (tetrahedralCyclicRawAction n H)

/-- Effective representatives act by their original matrices. -/
@[simp] theorem tetrahedralCyclicAction_mk (g : H) :
    tetrahedralCyclicAction n H (QuotientGroup.mk g) = tetrahedralCyclicRawAction n H g := rfl

/-- The effective action is faithful for every subgroup and positive left order. -/
theorem tetrahedralCyclicAction_injective : Function.Injective (tetrahedralCyclicAction n H) :=
  QuotientGroup.kerLift_injective _

/-- All effective matrices preserve the specified standard orientation. -/
theorem det_tetrahedralCyclicAction (g : TetrahedralCyclicEffective n H) :
    LinearMap.det (tetrahedralCyclicAction n H g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ le_rfl
    (fun g => det_circleProductAction n BinaryTetrahedral.representation g.val) g

/-- Mathematical finite enumeration of the actual quotient. -/
noncomputable instance tetrahedralCyclicEffectiveFintype :
    Fintype (TetrahedralCyclicEffective n H) := Fintype.ofFinite _

/-- Equality of arbitrary subgroup quotient elements is classical. -/
noncomputable instance tetrahedralCyclicEffectiveDecidableEq :
    DecidableEq (TetrahedralCyclicEffective n H) := Classical.decEq _

end IndexTheory.SphericalCotangentDefect
