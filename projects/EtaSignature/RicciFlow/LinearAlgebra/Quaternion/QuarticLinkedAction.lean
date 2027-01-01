/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.QuarticLinkEquiv
import RicciFlow.LinearAlgebra.Quaternion.ParityLinkedKernel

/-! # Actual actions of both quartic-linked generalized quaternion groups -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup.QuarticLink

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Odd n) (u : (ZMod 4)ˣ)

/-- Restrict the accepted actual two-sided action to the quartic fiber. -/
noncomputable def quarticLinkedRawAction :
    subgroup m n hn u →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (parityLinkedRawAction m n).comp (inclusion m n hn u)

/-- The actual raw kernel is exactly the intersection with the central diagonal,
including parameters at which the effective action is not free. -/
theorem quarticLinkedRawAction_kernel :
    (quarticLinkedRawAction m n hn u).ker = centralKernel m n hn u := by
  change (parityLinkedRawAction m n).ker.comap (inclusion m n hn u) = _
  rw [parityLinkedRawAction_kernel]
  rfl

/-- The actual descended representation on the canonical effective quotient. -/
noncomputable def quarticLinkedAction : Effective m n hn u →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift (centralKernel m n hn u) (quarticLinkedRawAction m n hn u)
    (quarticLinkedRawAction_kernel m n hn u).ge

/-- Quotient representatives retain their original two-sided matrices. -/
@[simp] theorem quarticLinkedAction_mk (g : subgroup m n hn u) :
    quarticLinkedAction m n hn u (QuotientGroup.mk g) =
      quarticLinkedRawAction m n hn u g := rfl

/-- The effective representation is faithful for every positive parameter pair. -/
theorem quarticLinkedAction_injective : Function.Injective (quarticLinkedAction m n hn u) := by
  apply (QuotientGroup.injective_lift_iff _ _ _).mpr
  exact (quarticLinkedRawAction_kernel m n hn u).symm

/-- The actual effective action preserves the fixed positive quaternion orientation. -/
theorem det_quarticLinkedAction (g : Effective m n hn u) :
    LinearMap.det (quarticLinkedAction m n hn u g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (4 * m) (binaryDihedralRep n) g.val) g

/-- For every even parameter, the explicit group equivalence preserves the actual
matrices, also when the actions are not free. -/
theorem quarticLinkedAction_eq_comp (hm : Even m) :
    quarticLinkedAction m n hn u =
      (parityLinkedAction m n).comp (evenEquiv m n hm hn u).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H g => rfl

/-- The inverse equivalence also preserves every actual matrix. -/
theorem quarticLinkedAction_evenEquiv_symm (hm : Even m)
    (g : QuaternionGroup.ParityLink.Effective m n) :
    quarticLinkedAction m n hn u ((evenEquiv m n hm hn u).symm g) =
      parityLinkedAction m n g := by
  rw [quarticLinkedAction_eq_comp m n hn u hm]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

end IndexTheory.SphericalCotangentDefect
