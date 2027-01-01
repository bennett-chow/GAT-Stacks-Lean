/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralRealization
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCyclic
import RicciFlow.EtaSignature.RightQuaternionEta

/-! # Exact eta of the actual binary tetrahedral spherical space form -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect
open scoped Quaternion

set_option maxRecDepth 8192 in
/-- Kernel evaluation on the 24-element group and its twelve distinct cyclic carriers. -/
theorem rightQuaternionEta_binaryTetrahedral :
    rightQuaternionEta BinaryTetrahedral.Group = 49 / 36 := by decide +kernel

/-- The actual right action has intrinsic matrix defect 49/36. -/
theorem cotangentDefect_binaryTetrahedral :
    cotangentDefect (quaternionRightAction.comp BinaryTetrahedral.representation) =
      49 / 36 := by
  rw [← rightQuaternionEta_eq_cotangentDefect _ BinaryTetrahedral.representation_injective,
    rightQuaternionEta_binaryTetrahedral]
  norm_num

open scoped Classical in
/-- Independent direct-coordinate check of the actual matrix defect. -/
theorem cotangentDefect_binaryTetrahedral_direct :
    cotangentDefect (quaternionRightAction.comp BinaryTetrahedral.representation) =
      49 / 36 := by
  rw [cotangentDefect_quaternionRightAction _ BinaryTetrahedral.representation_injective,
    Finset.sum_erase _ (by simp), BinaryTetrahedral.card]
  have hsum : (∑ g : BinaryTetrahedral.Group,
      (1 + (BinaryTetrahedral.representation g : ℍ).re) /
        (1 - (BinaryTetrahedral.representation g : ℍ).re)) = (98 / 3 : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) BinaryTetrahedral.cayley_sum
    push_cast at h
    exact h
  rw [hsum]
  norm_num

open scoped Classical in
/-- The actual nonidentity matrix contributions sum to -98/3. -/
theorem binaryTetrahedral_matrix_sum :
    (∑ g ∈ Finset.univ.erase (1 : BinaryTetrahedral.Group),
      rotationCotProduct (standardMatrix
        (quaternionRightAction (BinaryTetrahedral.representation g)).toLinearEquiv.toLinearMap)) =
      -98 / 3 := by
  have h := cotangentDefect_binaryTetrahedral
  unfold cotangentDefect at h
  rw [BinaryTetrahedral.card] at h
  norm_num only [Nat.cast_ofNat, MonoidHom.comp_apply] at h
  linarith

/-- Actual spectral eta of the binary tetrahedral quotient. -/
theorem etaEvenReal_binaryTetrahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _ BinaryTetrahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryTetrahedral.representation_injective)).orientation =
      49 / 36 := by
  rw [etaEvenReal_eq_rightQuaternionEta _ BinaryTetrahedral.representation_injective,
    rightQuaternionEta_binaryTetrahedral]
  norm_num

/-- Actual reduced spectral eta of the binary tetrahedral quotient. -/
theorem reducedEtaEvenReal_binaryTetrahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _ BinaryTetrahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryTetrahedral.representation_injective)).orientation =
      85 / 72 := by
  rw [reducedEtaEvenReal_eq_rightQuaternionEta _ BinaryTetrahedral.representation_injective,
    rightQuaternionEta_binaryTetrahedral]
  norm_num

/-- Actual opposite spectral eta of the binary tetrahedral quotient. -/
theorem etaEvenReal_opposite_binaryTetrahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _ BinaryTetrahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryTetrahedral.representation_injective)).orientation.opposite =
      -49 / 36 := by
  rw [etaEvenReal_opposite_eq_rightQuaternionEta _ BinaryTetrahedral.representation_injective,
    rightQuaternionEta_binaryTetrahedral]
  norm_num

/-- Actual opposite reduced spectral eta of the binary tetrahedral quotient. -/
theorem reducedEtaEvenReal_opposite_binaryTetrahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _ BinaryTetrahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryTetrahedral.representation)
        (det_quaternionRightAction_comp BinaryTetrahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryTetrahedral.representation_injective)).orientation.opposite =
      -13 / 72 := by
  rw [reducedEtaEvenReal_opposite_eq_rightQuaternionEta _
    BinaryTetrahedral.representation_injective,
    rightQuaternionEta_binaryTetrahedral]
  norm_num

end RicciFlow.EtaSignature
