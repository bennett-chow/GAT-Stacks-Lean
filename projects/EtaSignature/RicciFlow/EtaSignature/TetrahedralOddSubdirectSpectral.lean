/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralOddSubdirectEta

/-! # Actual spectral eta of the arbitrary subdirect tetrahedral actions -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m : ℕ) [NeZero m] (hm : Odd m)
  (H : Subgroup (Multiplicative (ZMod (3 * m)) × BinaryTetrahedral.Group))
  (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
  (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤)
  (h3 : 3 ∣ m)

/-- Real spectral eta of the actual oriented round quotient. -/
theorem etaEvenReal_tetrahedralOddSubdirect_eq_evaluator :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation =
      (tetrahedralInverseLinkEta m hm h3 : ℝ) := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _
    (tetrahedralOddSubdirectCertificates m hm H hleft hright hproper h3),
    rationalEta_tetrahedralOddSubdirectWeights]

/-- Reduced real spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_tetrahedralOddSubdirect_eq_evaluator :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation =
      ((tetrahedralInverseLinkEta m hm h3 : ℝ) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _
    (tetrahedralOddSubdirectCertificates m hm H hleft hright hproper h3),
    rationalEta_tetrahedralOddSubdirectWeights]

/-- Real spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEvenReal_opposite_tetrahedralOddSubdirect_eq_evaluator :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation.opposite =
      -(tetrahedralInverseLinkEta m hm h3 : ℝ) := by
  rw [etaEvenReal_opposite_eq_rationalEta _ _ _ _
    (tetrahedralOddSubdirectCertificates m hm H hleft hright hproper h3),
    rationalEta_tetrahedralOddSubdirectWeights]

/-- Reduced real spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralOddSubdirect_eq_evaluator :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation.opposite =
      (1 - (tetrahedralInverseLinkEta m hm h3 : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _
    (tetrahedralOddSubdirectCertificates m hm H hleft hright hproper h3),
    rationalEta_tetrahedralOddSubdirectWeights]

/-- Complex spectral eta of the actual oriented round quotient. -/
theorem etaEven_tetrahedralOddSubdirect_eq_evaluator :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation =
      (tetrahedralInverseLinkEta m hm h3 : ℂ) := by
  rw [← etaEvenReal_coe,
    etaEvenReal_tetrahedralOddSubdirect_eq_evaluator m hm H hleft hright hproper h3]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEven_tetrahedralOddSubdirect_eq_evaluator :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation =
      ((tetrahedralInverseLinkEta m hm h3 : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_tetrahedralOddSubdirect_eq_evaluator m hm H hleft hright hproper h3]
  push_cast
  rfl

/-- Complex spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEven_opposite_tetrahedralOddSubdirect_eq_evaluator :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation.opposite =
      -(tetrahedralInverseLinkEta m hm h3 : ℂ) := by
  rw [← etaEvenReal_coe,
    etaEvenReal_opposite_tetrahedralOddSubdirect_eq_evaluator m hm H hleft hright hproper h3]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEven_opposite_tetrahedralOddSubdirect_eq_evaluator :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3))
      (orthogonalSphereQuotientManifold (tetrahedralCyclicAction (3 * m) H)
        (det_tetrahedralCyclicAction (3 * m) H)
        (tetrahedralOddSubdirectAction_free m hm H hleft hright hproper h3)).orientation.opposite =
      (1 - (tetrahedralInverseLinkEta m hm h3 : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_opposite_tetrahedralOddSubdirect_eq_evaluator m hm H hleft hright hproper h3]
  push_cast
  rfl

end RicciFlow.EtaSignature
