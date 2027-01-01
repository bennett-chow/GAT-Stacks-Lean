/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyClosedEta

/-! # Exact spectral regression at the odd multiple-of-three parameter nine -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

/-- The existing canonical evaluator at n=9, derived from the uniform theorem. -/
theorem tetrahedralLinkFamilyEta_nine :
    tetrahedralLinkFamilyEta 9 (by decide) = (-487 / 972 : ℚ) := by
  rw [tetrahedralLinkFamilyEta_closedFormula]
  norm_num

/-- Exact real spectral eta of this actual quotient. -/
theorem etaEvenReal_tetrahedralLinkFamily_nine :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation =
      -487 / 972 := by
  rw [etaEvenReal_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_tetrahedralLinkFamily_nine :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation =
      485 / 1944 := by
  rw [reducedEtaEvenReal_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact opposite-orientation real spectral eta of this actual quotient. -/
theorem etaEvenReal_opposite_tetrahedralLinkFamily_nine :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation.opposite =
      487 / 972 := by
  rw [etaEvenReal_opposite_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact opposite-orientation reduced real spectral eta of this actual quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralLinkFamily_nine :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation.opposite =
      1459 / 1944 := by
  rw [reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact complex spectral eta of this actual quotient. -/
theorem etaEven_tetrahedralLinkFamily_nine :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation =
      -487 / 972 := by
  rw [etaEven_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_tetrahedralLinkFamily_nine :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation =
      485 / 1944 := by
  rw [reducedEtaEven_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact opposite-orientation complex spectral eta of this actual quotient. -/
theorem etaEven_opposite_tetrahedralLinkFamily_nine :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation.opposite =
      487 / 972 := by
  rw [etaEven_opposite_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

/-- Exact opposite-orientation reduced complex spectral eta of this actual quotient. -/
theorem reducedEtaEven_opposite_tetrahedralLinkFamily_nine :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9) (tetrahedralLinkFamilyAction_free 9 (by decide)))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction 9)
        (det_tetrahedralLinkFamilyAction 9)
        (tetrahedralLinkFamilyAction_free 9 (by decide))).orientation.opposite =
      1459 / 1944 := by
  rw [reducedEtaEven_opposite_eq_tetrahedralLinkFamily_closedFormula 9 (by decide)]
  norm_num

end RicciFlow.EtaSignature
