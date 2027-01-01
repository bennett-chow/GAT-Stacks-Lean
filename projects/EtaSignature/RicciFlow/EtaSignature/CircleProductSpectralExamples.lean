/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CircleProductExamples

/-! # Actual spectral values of the explicit mixed spherical quotients -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

/-- The actual intrinsic matrix defect of this mixed quotient. -/
theorem cotangentDefect_circle_three_quaternion_two :
    cotangentDefect (circleProductAction 3 (binaryDihedralRep 2)) = 17 / 36 := by
  rw [← circleProductEta_eq_cotangentDefect 3 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_three_quaternion_two]
  norm_num

/-- The actual etaEvenReal value with the fixed right/left action convention. -/
theorem etaEvenReal_circle_three_quaternion_two :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation =
      17 / 36 := by
  rw [etaEvenReal_eq_circleProductEta 3 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_three_quaternion_two]
  norm_num

/-- The actual reducedEtaEvenReal value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_circle_three_quaternion_two :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation =
      53 / 72 := by
  rw [reducedEtaEvenReal_eq_circleProductEta 3 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_three_quaternion_two]
  norm_num

/-- The actual etaEvenReal_opposite value with the fixed right/left action convention. -/
theorem etaEvenReal_opposite_circle_three_quaternion_two :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation.opposite =
      -(17 / 36) := by
  rw [etaEvenReal_opposite_eq_circleProductEta 3 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_three_quaternion_two]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_opposite_circle_three_quaternion_two :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 3 (binaryDihedralRep 2))
        (det_circleProductAction 3 (binaryDihedralRep 2))
        (circleProductAction_free 3 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation.opposite =
      19 / 72 := by
  rw [reducedEtaEvenReal_opposite_eq_circleProductEta 3 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_three_quaternion_two]
  norm_num

/-- The actual intrinsic matrix defect of this mixed quotient. -/
theorem cotangentDefect_circle_five_quaternion_two :
    cotangentDefect (circleProductAction 5 (binaryDihedralRep 2)) = 3 / 20 := by
  rw [← circleProductEta_eq_cotangentDefect 5 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel),
    circleProductEta_five_quaternion_two]
  norm_num

/-- The actual etaEvenReal value with the fixed right/left action convention. -/
theorem etaEvenReal_circle_five_quaternion_two :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation =
      3 / 20 := by
  rw [etaEvenReal_eq_circleProductEta 5 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_five_quaternion_two]
  norm_num

/-- The actual reducedEtaEvenReal value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_circle_five_quaternion_two :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation =
      23 / 40 := by
  rw [reducedEtaEvenReal_eq_circleProductEta 5 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_five_quaternion_two]
  norm_num

/-- The actual etaEvenReal_opposite value with the fixed right/left action convention. -/
theorem etaEvenReal_opposite_circle_five_quaternion_two :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation.opposite =
      -(3 / 20) := by
  rw [etaEvenReal_opposite_eq_circleProductEta 5 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_five_quaternion_two]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_opposite_circle_five_quaternion_two :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 2))
        (det_circleProductAction 5 (binaryDihedralRep 2))
        (circleProductAction_free 5 (binaryDihedralRep 2)
          (binaryDihedralRep_injective 2) (by decide +kernel))).orientation.opposite =
      17 / 40 := by
  rw [reducedEtaEvenReal_opposite_eq_circleProductEta 5 (binaryDihedralRep 2)
    (binaryDihedralRep_injective 2) (by decide +kernel), circleProductEta_five_quaternion_two]
  norm_num

/-- The actual intrinsic matrix defect of this mixed quotient. -/
theorem cotangentDefect_circle_five_quaternion_three :
    cotangentDefect (circleProductAction 5 (binaryDihedralRep 3)) = 19 / 90 := by
  rw [← circleProductEta_eq_cotangentDefect 5 (binaryDihedralRep 3)
    (binaryDihedralRep_injective 3) (by decide +kernel),
    circleProductEta_five_quaternion_three]
  norm_num

/-- The actual etaEvenReal value with the fixed right/left action convention. -/
theorem etaEvenReal_circle_five_quaternion_three :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel))).orientation =
      19 / 90 := by
  rw [etaEvenReal_eq_circleProductEta 5 (binaryDihedralRep 3)
    (binaryDihedralRep_injective 3) (by decide +kernel), circleProductEta_five_quaternion_three]
  norm_num

/-- The actual reducedEtaEvenReal value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_circle_five_quaternion_three :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel))).orientation =
      109 / 180 := by
  rw [reducedEtaEvenReal_eq_circleProductEta 5 (binaryDihedralRep 3)
    (binaryDihedralRep_injective 3) (by decide +kernel), circleProductEta_five_quaternion_three]
  norm_num

/-- The actual etaEvenReal_opposite value with the fixed right/left action convention. -/
theorem etaEvenReal_opposite_circle_five_quaternion_three :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel))).orientation.opposite =
      -(19 / 90) := by
  rw [etaEvenReal_opposite_eq_circleProductEta 5 (binaryDihedralRep 3)
    (binaryDihedralRep_injective 3) (by decide +kernel), circleProductEta_five_quaternion_three]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_opposite_circle_five_quaternion_three :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (binaryDihedralRep 3))
        (det_circleProductAction 5 (binaryDihedralRep 3))
        (circleProductAction_free 5 (binaryDihedralRep 3)
          (binaryDihedralRep_injective 3) (by decide +kernel))).orientation.opposite =
      71 / 180 := by
  rw [reducedEtaEvenReal_opposite_eq_circleProductEta 5 (binaryDihedralRep 3)
    (binaryDihedralRep_injective 3) (by decide +kernel), circleProductEta_five_quaternion_three]
  norm_num

/-- The actual intrinsic matrix defect of this mixed quotient. -/
theorem cotangentDefect_circle_five_binaryTetrahedral :
    cotangentDefect (circleProductAction 5 (BinaryTetrahedral.representation)) = 49 / 180 := by
  rw [← circleProductEta_eq_cotangentDefect 5 (BinaryTetrahedral.representation)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual etaEvenReal value with the fixed right/left action convention. -/
theorem etaEvenReal_circle_five_binaryTetrahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel))).orientation =
      49 / 180 := by
  rw [etaEvenReal_eq_circleProductEta 5 (BinaryTetrahedral.representation)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual reducedEtaEvenReal value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_circle_five_binaryTetrahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel))).orientation =
      229 / 360 := by
  rw [reducedEtaEvenReal_eq_circleProductEta 5 (BinaryTetrahedral.representation)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual etaEvenReal_opposite value with the fixed right/left action convention. -/
theorem etaEvenReal_opposite_circle_five_binaryTetrahedral :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel))).orientation.opposite =
      -(49 / 180) := by
  rw [etaEvenReal_opposite_eq_circleProductEta 5 (BinaryTetrahedral.representation)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

/-- The actual reducedEtaEvenReal_opposite value with the fixed right/left action convention. -/
theorem reducedEtaEvenReal_opposite_circle_five_binaryTetrahedral :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric
        (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel)))
      (orthogonalSphereQuotientManifold (circleProductAction 5 (BinaryTetrahedral.representation))
        (det_circleProductAction 5 (BinaryTetrahedral.representation))
        (circleProductAction_free 5 (BinaryTetrahedral.representation)
          (BinaryTetrahedral.representation_injective) (by decide +kernel))).orientation.opposite =
      131 / 360 := by
  rw [reducedEtaEvenReal_opposite_eq_circleProductEta 5 (BinaryTetrahedral.representation)
    (BinaryTetrahedral.representation_injective) (by decide +kernel),
    circleProductEta_five_binaryTetrahedral]
  norm_num

end RicciFlow.EtaSignature
