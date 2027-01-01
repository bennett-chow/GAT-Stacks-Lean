/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyClosedFormula

/-! # Closed real and complex signature eta values for the linked tetrahedral family -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (n : ℕ) [NeZero n] (hn : Odd n)

/-- Actual real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_eq_tetrahedralLinkFamily_closedFormula :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      (1 - (n : ℝ) / 6 - 1 / (108 * (n : ℝ))) := by
  rw [etaEvenReal_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- Actual reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_eq_tetrahedralLinkFamily_closedFormula :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      ((1 - (n : ℝ) / 6 - 1 / (108 * (n : ℝ))) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- Actual opposite-orientation real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_opposite_eq_tetrahedralLinkFamily_closedFormula :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      -(1 - (n : ℝ) / 6 - 1 / (108 * (n : ℝ))) := by
  rw [etaEvenReal_opposite_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- Actual opposite-orientation reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamily_closedFormula :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      (1 - (1 - (n : ℝ) / 6 - 1 / (108 * (n : ℝ)))) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_eq_tetrahedralLinkFamily_closedFormula :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      (1 - (n : ℂ) / 6 - 1 / (108 * (n : ℂ))) := by
  rw [etaEven_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_eq_tetrahedralLinkFamily_closedFormula :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      ((1 - (n : ℂ) / 6 - 1 / (108 * (n : ℂ))) + 1) / 2 := by
  rw [reducedEtaEven_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_opposite_eq_tetrahedralLinkFamily_closedFormula :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      -(1 - (n : ℂ) / 6 - 1 / (108 * (n : ℂ))) := by
  rw [etaEven_opposite_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_opposite_eq_tetrahedralLinkFamily_closedFormula :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      (1 - (1 - (n : ℂ) / 6 - 1 / (108 * (n : ℂ)))) / 2 := by
  rw [reducedEtaEven_opposite_eq_tetrahedralLinkFamilyEta n hn,
    tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  rfl

end RicciFlow.EtaSignature
