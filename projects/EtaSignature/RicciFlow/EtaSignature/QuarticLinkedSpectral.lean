/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.QuarticLinkedEta

/-! # Actual real and complex spectral eta of both quartic-linked presentations -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Odd n) (u : (ZMod 4)ˣ)
  (hm : Even m) (hcop : (4 * m).Coprime n)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEvenReal_eq_quarticLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation =
      (quarticLinkedEta m n hn u hcop : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (quarticLinkedCertificates m n hn u hm hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_eq_quarticLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation =
      ((quarticLinkedEta m n hn u hcop : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (quarticLinkedCertificates m n hn u hm hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEvenReal_opposite_eq_quarticLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation.opposite =
      -(quarticLinkedEta m n hn u hcop : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (quarticLinkedCertificates m n hn u hm hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_eq_quarticLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation.opposite =
      (1 - (quarticLinkedEta m n hn u hcop : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (quarticLinkedCertificates m n hn u hm hcop)

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEven_eq_quarticLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation =
      (quarticLinkedEta m n hn u hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_quarticLinkedEta m n hn u hm hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEven_eq_quarticLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation =
      ((quarticLinkedEta m n hn u hcop : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_quarticLinkedEta m n hn u hm hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem etaEven_opposite_eq_quarticLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation.opposite =
      -(quarticLinkedEta m n hn u hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_quarticLinkedEta m n hn u hm hcop]
  push_cast
  rfl

/-- The independently defined spectral invariant of the actual oriented round quotient. -/
theorem reducedEtaEven_opposite_eq_quarticLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u) (quarticLinkedAction_free m n hn u hm hcop))
      (orthogonalSphereQuotientManifold (quarticLinkedAction m n hn u)
        (det_quarticLinkedAction m n hn u)
        (quarticLinkedAction_free m n hn u hm hcop)).orientation.opposite =
      (1 - (quarticLinkedEta m n hn u hcop : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_quarticLinkedEta m n hn u hm hcop]
  push_cast
  rfl

end RicciFlow.EtaSignature
