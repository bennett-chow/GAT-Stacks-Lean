/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedCertificates
import RicciFlow.EtaSignature.UniversalEta

/-! # Rational evaluation of effective parity-linked actions -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect QuaternionGroup.ParityLink

/-- The exact rational evaluator on the canonical finite effective quotient. -/
def parityLinkedEta (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : (4 * m).Coprime n) : ℚ := rationalEta (parityLinkedWeights m n hcop)

/-- Evaluation uses the multiset of actual cyclic subgroup orders and the fixed CRT exponent. -/
theorem parityLinkedEta_eq_orderSum (m n : ℕ) [NeZero m] [NeZero n]
    (hcop : (4 * m).Coprime n) :
    parityLinkedEta m n hcop = -4 / (4 * m * n) *
      (((FiniteCyclicSubgroups.cyclicCarriers (Effective m n)).val.map Finset.card).map
        (DedekindSum.primitiveSumRat (ZMod.linkedCrtExponent hcop))).sum := by
  unfold parityLinkedEta parityLinkedWeights
  rw [rationalEta_uniformCyclicWeights_eq_orderSum _ _ _ rfl]
  rw [show Fintype.card (Effective m n) = 4 * m * n by
    simpa only [Nat.card_eq_fintype_card] using effective_card m n]
  push_cast
  rfl

variable (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m) (hcop : (4 * m).Coprime n)

include hm

/-- The executable effective-quotient evaluator equals the actual matrix defect. -/
theorem parityLinkedEta_eq_cotangentDefect :
    (parityLinkedEta m n hcop : ℝ) = cotangentDefect (parityLinkedAction m n) :=
  rationalEta_eq_cotangentDefect _ _ (parityLinkedCertificates m n hm hcop)

/-- Actual spectral eta of the effective quotient, with certificates produced internally. -/
theorem etaEvenReal_eq_parityLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      (parityLinkedEta m n hcop : ℝ) :=
  etaEvenReal_eq_rationalEta _ _ _ _ (parityLinkedCertificates m n hm hcop)

/-- Actual reduced spectral eta, with certificates produced internally. -/
theorem reducedEtaEvenReal_eq_parityLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      ((parityLinkedEta m n hcop : ℝ) + 1) / 2 :=
  reducedEtaEvenReal_eq_rationalEta _ _ _ _ (parityLinkedCertificates m n hm hcop)

/-- Actual opposite-orientation spectral eta, with certificates produced internally. -/
theorem etaEvenReal_opposite_eq_parityLinkedEta :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      -(parityLinkedEta m n hcop : ℝ) :=
  etaEvenReal_opposite_eq_rationalEta _ _ _ _ (parityLinkedCertificates m n hm hcop)

/-- Actual opposite reduced spectral eta, with certificates produced internally. -/
theorem reducedEtaEvenReal_opposite_eq_parityLinkedEta :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      (1 - (parityLinkedEta m n hcop : ℝ)) / 2 :=
  reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _ (parityLinkedCertificates m n hm hcop)

end RicciFlow.EtaSignature
