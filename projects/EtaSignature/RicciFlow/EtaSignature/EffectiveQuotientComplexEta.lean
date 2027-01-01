/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CentralCircleProductEta
import RicciFlow.EtaSignature.ParityLinkedEta

/-! # Complex spectral eta of effective two-sided quotients

These are equalities for the independently defined complex spectral invariant.
The real adapters and the proved vanishing imaginary part identify the same
rational value, retaining the kernel correction under orientation reversal.
-/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect CentralCyclicQuotient
open scoped Quaternion

section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (m : ℕ) [NeZero m] (hm : Odd m) (z : G) (hz : z ^ 2 = 1)
  (hc : ∀ g : G, Commute z g) (π : G →* unitary ℍ) (hπz : (π z : ℍ) = -1)
  (hπ : Function.Injective π) (hcop : m.Coprime (Fintype.card G))

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem etaEven_centralCircleProduct_eq :
    etaEven
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation =
      (circleProductEta m G hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_centralCircleProduct_eq m hm z hz hc π hπz hπ hcop]
  push_cast
  rfl

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem reducedEtaEven_centralCircleProduct_eq :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation =
      ((circleProductEta m G hcop : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_centralCircleProduct_eq m hm z hz hc π hπz hπ hcop]
  push_cast
  rfl

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem etaEven_opposite_centralCircleProduct_eq :
    etaEven
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation.opposite =
      -(circleProductEta m G hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_centralCircleProduct_eq m hm z hz hc π hπz hπ hcop]
  push_cast
  rfl

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem reducedEtaEven_opposite_centralCircleProduct_eq :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop))
      (orthogonalSphereQuotientManifold
        (centralCircleProductAction m hm z hz hc π hπz)
        (det_centralCircleProductAction m hm z hz hc π hπz)
        (centralCircleProductAction_free m hm z hz hc π hπz hπ hcop)).orientation.opposite =
      (1 - (circleProductEta m G hcop : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_opposite_centralCircleProduct_eq m hm z hz hc π hπz hπ hcop]
  push_cast
  rfl

end

section
variable (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m) (hcop : (4 * m).Coprime n)

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem etaEven_eq_parityLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      (parityLinkedEta m n hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_eq_parityLinkedEta m n hm hcop]
  push_cast
  rfl

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem reducedEtaEven_eq_parityLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop)).orientation =
      ((parityLinkedEta m n hcop : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_eq_parityLinkedEta m n hm hcop]
  push_cast
  rfl

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem etaEven_opposite_eq_parityLinkedEta :
    etaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      -(parityLinkedEta m n hcop : ℂ) := by
  rw [← etaEvenReal_coe, etaEvenReal_opposite_eq_parityLinkedEta m n hm hcop]
  push_cast
  rfl

/-- The complex spectral value, including its vanishing imaginary part. -/
theorem reducedEtaEven_opposite_eq_parityLinkedEta :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (parityLinkedAction m n)
        (det_parityLinkedAction m n) (parityLinkedAction_free m n hm hcop))
      (orthogonalSphereQuotientManifold (parityLinkedAction m n)
        (det_parityLinkedAction m n)
        (parityLinkedAction_free m n hm hcop)).orientation.opposite =
      (1 - (parityLinkedEta m n hcop : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_opposite_eq_parityLinkedEta m n hm hcop]
  push_cast
  rfl

end

end RicciFlow.EtaSignature
