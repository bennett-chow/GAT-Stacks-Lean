/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyRegressions

/-! # Exact spectral regressions for three members of the linked tetrahedral family -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

/-- Exact real spectral eta of this actual quotient. -/
theorem etaEvenReal_tetrahedralLinkFamily_one :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation =
      89 / 108 := by
  rw [etaEvenReal_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_tetrahedralLinkFamily_one :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation =
      197 / 216 := by
  rw [reducedEtaEvenReal_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact opposite-orientation real spectral eta of this actual quotient. -/
theorem etaEvenReal_opposite_tetrahedralLinkFamily_one :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation.opposite =
      -(89 / 108) := by
  rw [etaEvenReal_opposite_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact opposite-orientation reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralLinkFamily_one :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation.opposite =
      19 / 216 := by
  rw [reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact complex spectral eta of this actual quotient. -/
theorem etaEven_tetrahedralLinkFamily_one :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation =
      89 / 108 := by
  rw [etaEven_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_tetrahedralLinkFamily_one :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation =
      197 / 216 := by
  rw [reducedEtaEven_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact opposite-orientation complex spectral eta of this actual quotient. -/
theorem etaEven_opposite_tetrahedralLinkFamily_one :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation.opposite =
      -(89 / 108) := by
  rw [etaEven_opposite_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact opposite-orientation reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_opposite_tetrahedralLinkFamily_one :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1) (tetrahedralLinkFamilyAction_free 1 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 1)
        (det_tetrahedralLinkFamilyAction 1)
        (tetrahedralLinkFamilyAction_free 1 (by decide))).orientation.opposite =
      19 / 216 := by
  rw [reducedEtaEven_opposite_eq_tetrahedralLinkFamilyEta 1 (by decide),
    tetrahedralLinkFamilyEta_one]
  norm_num

/-- Exact real spectral eta of this actual quotient. -/
theorem etaEvenReal_tetrahedralLinkFamily_three :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation =
      161 / 324 := by
  rw [etaEvenReal_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_tetrahedralLinkFamily_three :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation =
      485 / 648 := by
  rw [reducedEtaEvenReal_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact opposite-orientation real spectral eta of this actual quotient. -/
theorem etaEvenReal_opposite_tetrahedralLinkFamily_three :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation.opposite =
      -(161 / 324) := by
  rw [etaEvenReal_opposite_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact opposite-orientation reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralLinkFamily_three :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation.opposite =
      163 / 648 := by
  rw [reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact complex spectral eta of this actual quotient. -/
theorem etaEven_tetrahedralLinkFamily_three :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation =
      161 / 324 := by
  rw [etaEven_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_tetrahedralLinkFamily_three :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation =
      485 / 648 := by
  rw [reducedEtaEven_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact opposite-orientation complex spectral eta of this actual quotient. -/
theorem etaEven_opposite_tetrahedralLinkFamily_three :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation.opposite =
      -(161 / 324) := by
  rw [etaEven_opposite_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact opposite-orientation reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_opposite_tetrahedralLinkFamily_three :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3) (tetrahedralLinkFamilyAction_free 3 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 3)
        (det_tetrahedralLinkFamilyAction 3)
        (tetrahedralLinkFamilyAction_free 3 (by decide))).orientation.opposite =
      163 / 648 := by
  rw [reducedEtaEven_opposite_eq_tetrahedralLinkFamilyEta 3 (by decide),
    tetrahedralLinkFamilyEta_three]
  norm_num

/-- Exact real spectral eta of this actual quotient. -/
theorem etaEvenReal_tetrahedralLinkFamily_five :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation =
      89 / 540 := by
  rw [etaEvenReal_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_tetrahedralLinkFamily_five :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation =
      629 / 1080 := by
  rw [reducedEtaEvenReal_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact opposite-orientation real spectral eta of this actual quotient. -/
theorem etaEvenReal_opposite_tetrahedralLinkFamily_five :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation.opposite =
      -(89 / 540) := by
  rw [etaEvenReal_opposite_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact opposite-orientation reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralLinkFamily_five :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation.opposite =
      451 / 1080 := by
  rw [reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact complex spectral eta of this actual quotient. -/
theorem etaEven_tetrahedralLinkFamily_five :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation =
      89 / 540 := by
  rw [etaEven_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_tetrahedralLinkFamily_five :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation =
      629 / 1080 := by
  rw [reducedEtaEven_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact opposite-orientation complex spectral eta of this actual quotient. -/
theorem etaEven_opposite_tetrahedralLinkFamily_five :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation.opposite =
      -(89 / 540) := by
  rw [etaEven_opposite_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

/-- Exact opposite-orientation reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_opposite_tetrahedralLinkFamily_five :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5) (tetrahedralLinkFamilyAction_free 5 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 5)
        (det_tetrahedralLinkFamilyAction 5)
        (tetrahedralLinkFamilyAction_free 5 (by decide))).orientation.opposite =
      451 / 1080 := by
  rw [reducedEtaEven_opposite_eq_tetrahedralLinkFamilyEta 5 (by decide),
    tetrahedralLinkFamilyEta_five]
  norm_num

end RicciFlow.EtaSignature
