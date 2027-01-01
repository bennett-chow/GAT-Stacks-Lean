/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyCertificates
import RicciFlow.EtaSignature.TetrahedralLinkFamilyEvaluation
import RicciFlow.EtaSignature.UniversalEta

/-! # Actual real and complex signature eta for the C(18n)–T* linked space form

The signature operator, spectral eta, round quotient metric and orientation are
those of the pinned geometric theory. Reduced values retain its kernel dimension
one; reversing orientation preserves this kernel correction.
-/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (n : ℕ) [NeZero n] (hn : Odd n)

/-- The executable evaluator equals the actual intrinsic matrix defect. -/
theorem tetrahedralLinkFamilyEta_eq_cotangentDefect :
    ((tetrahedralLinkFamilyEta n hn) : ℝ) = cotangentDefect (tetrahedralLinkFamilyAction n) :=
  rationalEta_eq_cotangentDefect _ _ (tetrahedralLinkFamilyCertificates n hn)

/-- Actual real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_eq_tetrahedralLinkFamilyEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      ((tetrahedralLinkFamilyEta n hn) : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (tetrahedralLinkFamilyCertificates n hn)

/-- Actual reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_eq_tetrahedralLinkFamilyEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      (((tetrahedralLinkFamilyEta n hn) : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (tetrahedralLinkFamilyCertificates n hn)

/-- Actual opposite-orientation real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_opposite_eq_tetrahedralLinkFamilyEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      -((tetrahedralLinkFamilyEta n hn) : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (tetrahedralLinkFamilyCertificates n hn)

/-- Actual opposite-orientation reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamilyEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      (1 - ((tetrahedralLinkFamilyEta n hn) : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (tetrahedralLinkFamilyCertificates n hn)

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_eq_tetrahedralLinkFamilyEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      ((tetrahedralLinkFamilyEta n hn) : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_tetrahedralLinkFamilyEta n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_eq_tetrahedralLinkFamilyEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn)).orientation =
      (((tetrahedralLinkFamilyEta n hn) : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_tetrahedralLinkFamilyEta n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_opposite_eq_tetrahedralLinkFamilyEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      -((tetrahedralLinkFamilyEta n hn) : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_tetrahedralLinkFamilyEta n hn]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_opposite_eq_tetrahedralLinkFamilyEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n) (tetrahedralLinkFamilyAction_free n hn))
      (orthogonalSphereQuotientManifold (tetrahedralLinkFamilyAction n)
        (det_tetrahedralLinkFamilyAction n)
        (tetrahedralLinkFamilyAction_free n hn)).orientation.opposite =
      (1 - ((tetrahedralLinkFamilyEta n hn) : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_tetrahedralLinkFamilyEta n hn]
  push_cast
  rfl

end RicciFlow.EtaSignature
