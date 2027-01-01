/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryIcosahedral
import RicciFlow.EtaSignature.RightQuaternionEta

/-! # Exact eta of the actual binary icosahedral spherical space form -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect
open scoped Quaternion

open scoped Classical in
/-- The computational and actual icosahedral presentations give the same matrix defect. -/
theorem cotangentDefect_binaryIcosahedral_eq_actual :
    cotangentDefect (quaternionRightAction.comp BinaryIcosahedral.representation) =
      cotangentDefect (quaternionRightAction.comp binaryIcosahedralGroup.subtype) := by
  rw [cotangentDefect_quaternionRightAction _ BinaryIcosahedral.representation_injective,
    cotangentDefect_quaternionRightAction _ (Subgroup.subtype_injective _),
    Finset.sum_erase _ (by simp), Finset.sum_erase _ (by simp)]
  rw [Fintype.card_congr BinaryIcosahedral.actualEquiv.toEquiv]
  have hs := Fintype.sum_equiv BinaryIcosahedral.actualEquiv.toEquiv
    (fun g : BinaryIcosahedral.Group => (1 + (BinaryIcosahedral.representation g : ℍ).re) /
      (1 - (BinaryIcosahedral.representation g : ℍ).re))
    (fun g : binaryIcosahedralGroup => (1 + (g.val : ℍ).re) / (1 - (g.val : ℍ).re))
    (fun _ => rfl)
  rw [hs]
  rfl

/-- Exact rational evaluator value, using the proved equivalence and the existing defect theorem. -/
theorem rightQuaternionEta_binaryIcosahedral :
    rightQuaternionEta BinaryIcosahedral.Group = 361 / 180 := by
  apply Rat.cast_injective (α := ℝ)
  rw [rightQuaternionEta_eq_cotangentDefect _ BinaryIcosahedral.representation_injective,
    cotangentDefect_binaryIcosahedral_eq_actual,
    SphericalCotangentDefect.cotangentDefect_binaryIcosahedral]
  norm_num

/-- The actual right action of the computational model has intrinsic matrix defect 361/180. -/
theorem cotangentDefect_binaryIcosahedral :
    cotangentDefect (quaternionRightAction.comp BinaryIcosahedral.representation) =
      361 / 180 := by
  rw [cotangentDefect_binaryIcosahedral_eq_actual,
    SphericalCotangentDefect.cotangentDefect_binaryIcosahedral]

open scoped Classical in
/-- The actual nonidentity matrix contributions sum to -722/3. -/
theorem binaryIcosahedral_matrix_sum :
    (∑ g ∈ Finset.univ.erase (1 : BinaryIcosahedral.Group),
      rotationCotProduct (standardMatrix
        (quaternionRightAction (BinaryIcosahedral.representation g)).toLinearEquiv.toLinearMap)) =
      -722 / 3 := by
  have h := cotangentDefect_binaryIcosahedral
  unfold cotangentDefect at h
  rw [BinaryIcosahedral.card] at h
  norm_num only [Nat.cast_ofNat, MonoidHom.comp_apply] at h
  linarith

/-- Actual spectral eta of the binary icosahedral quotient. -/
theorem etaEvenReal_binaryIcosahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _ BinaryIcosahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryIcosahedral.representation_injective)).orientation =
      361 / 180 := by
  rw [etaEvenReal_eq_rightQuaternionEta _ BinaryIcosahedral.representation_injective,
    rightQuaternionEta_binaryIcosahedral]
  norm_num

/-- Actual reduced spectral eta of the binary icosahedral quotient. -/
theorem reducedEtaEvenReal_binaryIcosahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _ BinaryIcosahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryIcosahedral.representation_injective)).orientation =
      541 / 360 := by
  rw [reducedEtaEvenReal_eq_rightQuaternionEta _ BinaryIcosahedral.representation_injective,
    rightQuaternionEta_binaryIcosahedral]
  norm_num

/-- Actual opposite spectral eta of the binary icosahedral quotient. -/
theorem etaEvenReal_opposite_binaryIcosahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _ BinaryIcosahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryIcosahedral.representation_injective)).orientation.opposite =
      -361 / 180 := by
  rw [etaEvenReal_opposite_eq_rightQuaternionEta _ BinaryIcosahedral.representation_injective,
    rightQuaternionEta_binaryIcosahedral]
  norm_num

/-- Actual opposite reduced spectral eta of the binary icosahedral quotient. -/
theorem reducedEtaEvenReal_opposite_binaryIcosahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _ BinaryIcosahedral.representation_injective))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp BinaryIcosahedral.representation)
        (det_quaternionRightAction_comp BinaryIcosahedral.representation)
        (quaternionRightAction_comp_free _
          BinaryIcosahedral.representation_injective)).orientation.opposite =
      -181 / 360 := by
  rw [reducedEtaEvenReal_opposite_eq_rightQuaternionEta _
    BinaryIcosahedral.representation_injective,
    rightQuaternionEta_binaryIcosahedral]
  norm_num

/-- Actual spectral eta on the original pinned binary icosahedral quotient. -/
theorem etaEvenReal_binaryIcosahedralGroup :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _ (Subgroup.subtype_injective binaryIcosahedralGroup)))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _
          (Subgroup.subtype_injective binaryIcosahedralGroup))).orientation =
      361 / 180 := by
  rw [etaEvenReal_eq_cotangentDefect,
    SphericalCotangentDefect.cotangentDefect_binaryIcosahedral]

/-- Actual reduced spectral eta on the original pinned icosahedral quotient. -/
theorem reducedEtaEvenReal_binaryIcosahedralGroup :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _ (Subgroup.subtype_injective binaryIcosahedralGroup)))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _
          (Subgroup.subtype_injective binaryIcosahedralGroup))).orientation =
      541 / 360 := by
  rw [reducedEtaEvenReal_eq_cotangentDefect,
    SphericalCotangentDefect.cotangentDefect_binaryIcosahedral]
  norm_num

/-- Actual opposite spectral eta on the original pinned icosahedral quotient. -/
theorem etaEvenReal_opposite_binaryIcosahedralGroup :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _ (Subgroup.subtype_injective binaryIcosahedralGroup)))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _
          (Subgroup.subtype_injective binaryIcosahedralGroup))).orientation.opposite =
      -361 / 180 := by
  rw [etaEvenReal_opposite_eq_neg_cotangentDefect,
    SphericalCotangentDefect.cotangentDefect_binaryIcosahedral]
  norm_num

/-- Actual opposite reduced spectral eta on the original pinned icosahedral quotient. -/
theorem reducedEtaEvenReal_opposite_binaryIcosahedralGroup :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _ (Subgroup.subtype_injective binaryIcosahedralGroup)))
      (orthogonalSphereQuotientManifold
        (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
        (det_quaternionRightAction_comp binaryIcosahedralGroup.subtype)
        (quaternionRightAction_comp_free _
          (Subgroup.subtype_injective binaryIcosahedralGroup))).orientation.opposite =
      -181 / 360 := by
  rw [reducedEtaEvenReal_opposite_eq_cotangentDefect,
    SphericalCotangentDefect.cotangentDefect_binaryIcosahedral]
  norm_num

end RicciFlow.EtaSignature
