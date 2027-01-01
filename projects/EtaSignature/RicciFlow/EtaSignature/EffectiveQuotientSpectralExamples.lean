/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CentralCircleProductEta
import RicciFlow.EtaSignature.CircleProductExamples
import RicciFlow.EtaSignature.ParityLinkedExamples
import RicciFlow.LinearAlgebra.Quaternion.CentralCircleProductExamples

/-! # Exact spectral values on the actual effective two-sided quotients

Each theorem uses the specified descended action, its actual quotient round
metric and positive orientation. Reduced values retain the one-dimensional kernel.
-/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

/-- The intrinsic defect of the actual order-24 parity-linked quotient. -/
theorem cotangentDefect_parity_two_three :
    cotangentDefect (parityLinkedAction 2 3) = 19 / 36 := by
  rw [← parityLinkedEta_eq_cotangentDefect 2 3 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_three]
  norm_num

/-- The actual etaEvenReal value of the specified effective parity-linked quotient. -/
theorem etaEvenReal_parity_two_three :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel) (by decide +kernel))).orientation =
      19 / 36 := by
  rw [etaEvenReal_eq_parityLinkedEta 2 3 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_three]
  norm_num

/-- The actual reducedEtaEvenReal value of the specified effective parity-linked quotient. -/
theorem reducedEtaEvenReal_parity_two_three :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel) (by decide +kernel))).orientation =
      55 / 72 := by
  rw [reducedEtaEvenReal_eq_parityLinkedEta 2 3 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_three]
  norm_num

/-- The actual etaEvenReal_opposite value of the specified effective parity-linked quotient. -/
theorem etaEvenReal_opposite_parity_two_three :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel)
          (by decide +kernel))).orientation.opposite =
      -(19 / 36) := by
  rw [etaEvenReal_opposite_eq_parityLinkedEta 2 3 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_three]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value of the actual parity-linked quotient. -/
theorem reducedEtaEvenReal_opposite_parity_two_three :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 3)
        (det_parityLinkedAction 2 3)
        (parityLinkedAction_free 2 3 (by decide +kernel)
          (by decide +kernel))).orientation.opposite =
      17 / 72 := by
  rw [reducedEtaEvenReal_opposite_eq_parityLinkedEta 2 3 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_three]
  norm_num

/-- The intrinsic defect of the actual order-40 parity-linked quotient. -/
theorem cotangentDefect_parity_two_five :
    cotangentDefect (parityLinkedAction 2 5) = 17 / 20 := by
  rw [← parityLinkedEta_eq_cotangentDefect 2 5 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_five]
  norm_num

/-- The actual etaEvenReal value of the specified effective parity-linked quotient. -/
theorem etaEvenReal_parity_two_five :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel) (by decide +kernel))).orientation =
      17 / 20 := by
  rw [etaEvenReal_eq_parityLinkedEta 2 5 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_five]
  norm_num

/-- The actual reducedEtaEvenReal value of the specified effective parity-linked quotient. -/
theorem reducedEtaEvenReal_parity_two_five :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel) (by decide +kernel))).orientation =
      37 / 40 := by
  rw [reducedEtaEvenReal_eq_parityLinkedEta 2 5 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_five]
  norm_num

/-- The actual etaEvenReal_opposite value of the specified effective parity-linked quotient. -/
theorem etaEvenReal_opposite_parity_two_five :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel)
          (by decide +kernel))).orientation.opposite =
      -(17 / 20) := by
  rw [etaEvenReal_opposite_eq_parityLinkedEta 2 5 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_five]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value of the actual parity-linked quotient. -/
theorem reducedEtaEvenReal_opposite_parity_two_five :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (parityLinkedAction 2 5)
        (det_parityLinkedAction 2 5)
        (parityLinkedAction_free 2 5 (by decide +kernel)
          (by decide +kernel))).orientation.opposite =
      3 / 40 := by
  rw [reducedEtaEvenReal_opposite_eq_parityLinkedEta 2 5 (by decide +kernel) (by decide +kernel),
    parityLinkedEta_two_five]
  norm_num

/-- The intrinsic defect of the actual diagonal central quotient. -/
theorem cotangentDefect_central_six_quaternion_two :
    cotangentDefect (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)) = 17 / 36 := by
  rw [← circleProductEta_eq_centralCircleProductDefect 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_three_quaternion_two]
  norm_num

/-- The actual etaEvenReal value on the specified diagonal central quotient. -/
theorem etaEvenReal_central_six_quaternion_two :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel))).orientation = 17 / 36 := by
  rw [etaEvenReal_centralCircleProduct_eq 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_three_quaternion_two]
  norm_num

/-- The actual reducedEtaEvenReal value on the specified diagonal central quotient. -/
theorem reducedEtaEvenReal_central_six_quaternion_two :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel))).orientation = 53 / 72 := by
  rw [reducedEtaEvenReal_centralCircleProduct_eq 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_three_quaternion_two]
  norm_num

/-- The actual etaEvenReal_opposite value on the specified diagonal central quotient. -/
theorem etaEvenReal_opposite_central_six_quaternion_two :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel))).orientation.opposite = -(17 / 36) := by
  rw [etaEvenReal_opposite_centralCircleProduct_eq 3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_three_quaternion_two]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value on the specified diagonal central quotient. -/
theorem reducedEtaEvenReal_opposite_central_six_quaternion_two :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (det_centralCircleProductAction 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2))
        (centralCircleProductAction_free 3 (by decide +kernel) (QuaternionGroup.a 2)
        (by decide +kernel) (by
          change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
          decide +kernel)
        (binaryDihedralRep 2) (binaryDihedralRep_half 2)
        (binaryDihedralRep_injective 2)
          (by decide +kernel))).orientation.opposite = 19 / 72 := by
  rw [reducedEtaEvenReal_opposite_centralCircleProduct_eq
    3 (by decide +kernel) (QuaternionGroup.a 2)
    (by decide +kernel) (by
      change ∀ g : QuaternionGroup 2, QuaternionGroup.a 2 * g = g * QuaternionGroup.a 2
      decide +kernel)
    (binaryDihedralRep 2) (binaryDihedralRep_half 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_three_quaternion_two]
  norm_num

/-- The intrinsic defect of the actual diagonal central quotient. -/
theorem cotangentDefect_central_ten_binaryTetrahedral :
    cotangentDefect (centralCircleProductAction 5 (by decide +kernel)
        BinaryTetrahedral.centralSign
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)) =
      49 / 180 := by
  rw [← circleProductEta_eq_centralCircleProductDefect
    5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual etaEvenReal value on the specified diagonal central quotient. -/
theorem etaEvenReal_central_ten_binaryTetrahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel))).orientation = 49 / 180 := by
  rw [etaEvenReal_centralCircleProduct_eq 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual reducedEtaEvenReal value on the specified diagonal central quotient. -/
theorem reducedEtaEvenReal_central_ten_binaryTetrahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel))).orientation = 229 / 360 := by
  rw [reducedEtaEvenReal_centralCircleProduct_eq
    5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual etaEvenReal_opposite value on the specified diagonal central quotient. -/
theorem etaEvenReal_opposite_central_ten_binaryTetrahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel))).orientation.opposite = -(49 / 180) := by
  rw [etaEvenReal_opposite_centralCircleProduct_eq
    5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value on the specified diagonal central quotient. -/
theorem reducedEtaEvenReal_opposite_central_ten_binaryTetrahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel)))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (det_centralCircleProductAction 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign))
        (centralCircleProductAction_free 5 (by decide +kernel) (BinaryTetrahedral.centralSign)
        BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
        (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
        (BinaryTetrahedral.representation_injective)
          (by decide +kernel))).orientation.opposite = 131 / 360 := by
  rw [reducedEtaEvenReal_opposite_centralCircleProduct_eq
    5 (by decide +kernel) (BinaryTetrahedral.centralSign)
    BinaryTetrahedral.centralSign_sq BinaryTetrahedral.centralSign_commute
    (BinaryTetrahedral.representation) (BinaryTetrahedral.representation_centralSign)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

end RicciFlow.EtaSignature
