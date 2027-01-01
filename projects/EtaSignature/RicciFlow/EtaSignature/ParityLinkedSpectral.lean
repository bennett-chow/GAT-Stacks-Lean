/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedFormula

/-! # Actual real and complex spectral values for the parity-linked family -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m) (hcop : (4 * m).Coprime n)

/-- Actual real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_eq_parityLinkedEtaFast :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      ((parityLinkedEtaFast m n hcop) : ℝ) := by
  rw [parityLinkedEtaFast_eq m n hm hcop]
  exact etaEvenReal_eq_parityLinkedEta m n hm hcop

/-- Actual reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_eq_parityLinkedEtaFast :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      (((parityLinkedEtaFast m n hcop) : ℝ) + 1) / 2 := by
  rw [parityLinkedEtaFast_eq m n hm hcop]
  exact reducedEtaEvenReal_eq_parityLinkedEta m n hm hcop

/-- Actual opposite-orientation real spectral eta, with certificates supplied internally. -/
theorem etaEvenReal_opposite_eq_parityLinkedEtaFast :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      -((parityLinkedEtaFast m n hcop) : ℝ) := by
  rw [parityLinkedEtaFast_eq m n hm hcop]
  exact etaEvenReal_opposite_eq_parityLinkedEta m n hm hcop

/-- Actual opposite-orientation reduced real spectral eta, with certificates supplied internally. -/
theorem reducedEtaEvenReal_opposite_eq_parityLinkedEtaFast :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      (1 - ((parityLinkedEtaFast m n hcop) : ℝ)) / 2 := by
  rw [parityLinkedEtaFast_eq m n hm hcop]
  exact reducedEtaEvenReal_opposite_eq_parityLinkedEta m n hm hcop

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_eq_parityLinkedEtaFast :
    etaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      ((parityLinkedEtaFast m n hcop) : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_parityLinkedEtaFast m n hm hcop]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_eq_parityLinkedEtaFast :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      (((parityLinkedEtaFast m n hcop) : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_eq_parityLinkedEtaFast m n hm hcop]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem etaEven_opposite_eq_parityLinkedEtaFast :
    etaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      -((parityLinkedEtaFast m n hcop) : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_parityLinkedEtaFast m n hm hcop]
  push_cast
  rfl

/-- The independently defined complex spectral invariant has the same real value. -/
theorem reducedEtaEven_opposite_eq_parityLinkedEtaFast :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      (1 - ((parityLinkedEtaFast m n hcop) : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe, reducedEtaEvenReal_opposite_eq_parityLinkedEtaFast m n hm hcop]
  push_cast
  rfl

end RicciFlow.EtaSignature
