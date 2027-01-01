/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralInverseLinkEta

/-! # Actual spectral eta of the inverse-character tetrahedral link -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m : ℕ) [NeZero m] (hm : Odd m) (h3 : 3 ∣ m)

/-- Real spectral eta of the actual oriented round quotient. -/
theorem etaEvenReal_eq_tetrahedralInverseLinkEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation =
      (tetrahedralInverseLinkEta m hm h3 : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (tetrahedralInverseLinkCertificates m hm h3)

/-- Reduced real spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_eq_tetrahedralInverseLinkEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation =
      ((tetrahedralInverseLinkEta m hm h3 : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (tetrahedralInverseLinkCertificates m hm h3)

/-- Real spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEvenReal_opposite_eq_tetrahedralInverseLinkEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation.opposite =
      -(tetrahedralInverseLinkEta m hm h3 : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (tetrahedralInverseLinkCertificates m hm h3)

/-- Reduced real spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_eq_tetrahedralInverseLinkEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation.opposite =
      (1 - (tetrahedralInverseLinkEta m hm h3 : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (tetrahedralInverseLinkCertificates m hm h3)

/-- Complex spectral eta of the actual oriented round quotient. -/
theorem etaEven_eq_tetrahedralInverseLinkEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation =
      (tetrahedralInverseLinkEta m hm h3 : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_tetrahedralInverseLinkEta m hm h3]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEven_eq_tetrahedralInverseLinkEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation =
      ((tetrahedralInverseLinkEta m hm h3 : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_tetrahedralInverseLinkEta m hm h3]
  push_cast
  rfl

/-- Complex spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEven_opposite_eq_tetrahedralInverseLinkEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation.opposite =
      -(tetrahedralInverseLinkEta m hm h3 : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_tetrahedralInverseLinkEta m hm h3]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEven_opposite_eq_tetrahedralInverseLinkEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m) (tetrahedralInverseLinkAction_free m hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralInverseLinkAction m)
        (det_tetrahedralInverseLinkAction m)
        (tetrahedralInverseLinkAction_free m hm h3)).orientation.opposite =
      (1 - (tetrahedralInverseLinkEta m hm h3 : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_tetrahedralInverseLinkEta m hm h3]
  push_cast
  rfl

end RicciFlow.EtaSignature
