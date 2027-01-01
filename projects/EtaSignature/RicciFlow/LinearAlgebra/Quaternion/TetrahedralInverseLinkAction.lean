/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.CubicInverseLinkEnumeration
import RicciFlow.LinearAlgebra.Quaternion.SwapConjugacy
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCubicLinkFreeness
import RicciFlow.LinearAlgebra.Orthogonal.Conjugacy

/-! # Positive transport of the inverse-character tetrahedral link -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CubicInverseLink
open scoped Quaternion Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (m : ℕ) [NeZero m]

/-- Restrict the actual two-sided representation to the inverse-character fiber. -/
noncomputable def tetrahedralInverseLinkRawAction : subgroup m →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (6 * m) BinaryTetrahedral.representation).comp (subgroup m).subtype

/-- The concrete right frame intertwines the actual raw matrices. -/
theorem tetrahedralInverseLinkRawAction_intertwining (g : subgroup m) :
    tetrahedralCubicLinkRawAction m (rawEquiv m g) * quaternionSwapFrame =
      quaternionSwapFrame * tetrahedralInverseLinkRawAction m g := by
  apply quaternionTwoSidedAction_swap
  exact BinaryTetrahedral.representation_characterReversal g.val.2

/-- The specified diagonal is the full actual kernel for every positive parameter. -/
theorem tetrahedralInverseLinkRawAction_kernel :
    (tetrahedralInverseLinkRawAction m).ker = centralKernel m := by
  ext g
  change tetrahedralInverseLinkRawAction m g = 1 ↔
    rawEquiv m g ∈ BinaryTetrahedral.CubicLink.centralKernel m
  rw [← tetrahedralCubicLinkRawAction_kernel m]
  change _ ↔ tetrahedralCubicLinkRawAction m (rawEquiv m g) = 1
  have h := tetrahedralInverseLinkRawAction_intertwining m g
  constructor
  · intro hg
    rw [hg, mul_one] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  · intro hg
    rw [hg, one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- Descend the actual matrices through their explicit diagonal kernel. -/
noncomputable def tetrahedralInverseLinkAction : Effective m →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift (centralKernel m) (tetrahedralInverseLinkRawAction m)
    (le_of_eq (tetrahedralInverseLinkRawAction_kernel m).symm)

/-- The quotient action keeps the actual raw representative matrix. -/
@[simp] theorem tetrahedralInverseLinkAction_mk (g : subgroup m) :
    tetrahedralInverseLinkAction m (QuotientGroup.mk g) =
      tetrahedralInverseLinkRawAction m g := rfl

/-- The same positive frame intertwines the actual effective quotient actions. -/
theorem tetrahedralInverseLinkAction_intertwining (g : Effective m) :
    tetrahedralCubicLinkAction m (effectiveEquiv m g) * quaternionSwapFrame =
      quaternionSwapFrame * tetrahedralInverseLinkAction m g := by
  induction g using QuotientGroup.induction_on with
  | H g => exact tetrahedralInverseLinkRawAction_intertwining m g

/-- The actual raw matrix equation in the inverse group-transport direction. -/
theorem tetrahedralInverseLinkRawAction_intertwining_symm
    (g : BinaryTetrahedral.CubicLink.subgroup m) :
    tetrahedralInverseLinkRawAction m ((rawEquiv m).symm g) * quaternionSwapFrame⁻¹ =
      quaternionSwapFrame⁻¹ * tetrahedralCubicLinkRawAction m g := by
  have h := tetrahedralInverseLinkRawAction_intertwining m ((rawEquiv m).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  apply mul_left_cancel (a := quaternionSwapFrame)
  rw [← mul_assoc, ← h]
  simp [mul_assoc]

/-- The actual quotient matrix equation in the inverse group-transport direction. -/
theorem tetrahedralInverseLinkAction_intertwining_symm
    (g : BinaryTetrahedral.CubicLink.Effective m) :
    tetrahedralInverseLinkAction m ((effectiveEquiv m).symm g) * quaternionSwapFrame⁻¹ =
      quaternionSwapFrame⁻¹ * tetrahedralCubicLinkAction m g := by
  induction g using QuotientGroup.induction_on with
  | H g => exact tetrahedralInverseLinkRawAction_intertwining_symm m g

/-- The effective quotient is faithful at free and nonfree parameters alike. -/
theorem tetrahedralInverseLinkAction_injective :
    Function.Injective (tetrahedralInverseLinkAction m) := by
  apply (QuotientGroup.injective_lift_iff _ _ _).mpr
  exact (tetrahedralInverseLinkRawAction_kernel m).symm

/-- Every actual inverse-linked matrix preserves the chosen standard orientation. -/
theorem det_tetrahedralInverseLinkAction (g : Effective m) :
    LinearMap.det (tetrahedralInverseLinkAction m g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (6 * m) BinaryTetrahedral.representation g.val) g

/-- The positive inverse-character transport preserves the exact sharp free domain. -/
theorem tetrahedralInverseLinkAction_free_iff :
    (∀ g : Effective m, ∀ x : S3, tetrahedralInverseLinkAction m g (x : E4) = x → g = 1) ↔
      Odd m ∧ 3 ∣ m := by
  rw [RicciFlow.OrthogonalAction.free_iff_of_intertwining
    (tetrahedralInverseLinkAction m) (tetrahedralCubicLinkAction m)
    (effectiveEquiv m) quaternionSwapFrame (tetrahedralInverseLinkAction_intertwining m) 1]
  exact tetrahedralCubicLinkAction_free_iff m

/-- The inverse-linked action is free on every positive odd multiple of three. -/
theorem tetrahedralInverseLinkAction_free (hm : Odd m) (h3 : 3 ∣ m) :
    ∀ g : Effective m, ∀ x : S3, tetrahedralInverseLinkAction m g (x : E4) = x → g = 1 :=
  (tetrahedralInverseLinkAction_free_iff m).mpr ⟨hm, h3⟩

end IndexTheory.SphericalCotangentDefect
