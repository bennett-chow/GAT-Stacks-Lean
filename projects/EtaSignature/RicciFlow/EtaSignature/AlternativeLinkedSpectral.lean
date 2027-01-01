/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.AlternativeLinkedEta

/-! # Actual real and complex spectral eta of both alternative-linked presentations -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n) (ε : ZMod 2)
  (hcop : m.Coprime (Fintype.card (QuaternionGroup n)))

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEvenReal_eq_alternativeLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation =
      (alternativeLinkedEta m n hn ε hcop : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (alternativeLinkedCertificates m n hn ε hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_eq_alternativeLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation =
      ((alternativeLinkedEta m n hn ε hcop : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (alternativeLinkedCertificates m n hn ε hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEvenReal_opposite_eq_alternativeLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation.opposite =
      -(alternativeLinkedEta m n hn ε hcop : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (alternativeLinkedCertificates m n hn ε hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_eq_alternativeLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation.opposite =
      (1 - (alternativeLinkedEta m n hn ε hcop : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (alternativeLinkedCertificates m n hn ε hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEven_eq_alternativeLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation =
      (alternativeLinkedEta m n hn ε hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_alternativeLinkedEta m n hn ε hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEven_eq_alternativeLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation =
      ((alternativeLinkedEta m n hn ε hcop : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_alternativeLinkedEta m n hn ε hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEven_opposite_eq_alternativeLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation.opposite =
      -(alternativeLinkedEta m n hn ε hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_alternativeLinkedEta m n hn ε hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEven_opposite_eq_alternativeLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε) (alternativeLinkedAction_free m n hn ε hcop))
      (orthogonalSphereQuotientManifold (alternativeLinkedAction m n hn ε)
        (det_alternativeLinkedAction m n hn ε)
        (alternativeLinkedAction_free m n hn ε hcop)).orientation.opposite =
      (1 - (alternativeLinkedEta m n hn ε hcop : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_alternativeLinkedEta m n hn ε hcop]
  push_cast
  rfl

end RicciFlow.EtaSignature
