/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.OctahedralLinkedEta

/-! # Actual real and complex spectral eta of the octahedral parity links -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m : ℕ) [NeZero m] (hcop : m.Coprime 48)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEvenReal_eq_octahedralLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation =
      (octahedralLinkedEta m hcop : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (octahedralLinkedCertificates m hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_eq_octahedralLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation =
      ((octahedralLinkedEta m hcop : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (octahedralLinkedCertificates m hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEvenReal_opposite_eq_octahedralLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation.opposite =
      -(octahedralLinkedEta m hcop : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (octahedralLinkedCertificates m hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_eq_octahedralLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation.opposite =
      (1 - (octahedralLinkedEta m hcop : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (octahedralLinkedCertificates m hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEven_eq_octahedralLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation =
      (octahedralLinkedEta m hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_octahedralLinkedEta m hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEven_eq_octahedralLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation =
      ((octahedralLinkedEta m hcop : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_octahedralLinkedEta m hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEven_opposite_eq_octahedralLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation.opposite =
      -(octahedralLinkedEta m hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_octahedralLinkedEta m hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEven_opposite_eq_octahedralLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (octahedralLinkedAction m)
        (det_octahedralLinkedAction m) (octahedralLinkedAction_free m hcop))
      (orthogonalSphereQuotientManifold (octahedralLinkedAction m)
        (det_octahedralLinkedAction m)
        (octahedralLinkedAction_free m hcop)).orientation.opposite =
      (1 - (octahedralLinkedEta m hcop : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_octahedralLinkedEta m hcop]
  push_cast
  rfl

end RicciFlow.EtaSignature
