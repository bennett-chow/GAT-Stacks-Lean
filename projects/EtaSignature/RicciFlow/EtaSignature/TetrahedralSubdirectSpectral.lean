/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralSubdirectEta

/-! # Actual spectral eta of the arbitrary subdirect tetrahedral actions -/

namespace RicciFlow.EtaSignature

open IndexTheory SphericalCotangentDefect

variable (m : ℕ) [NeZero m]
  (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
  (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
  (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤)
  (hm : Odd m) (h3 : 3 ∣ m)

/-- Real spectral eta of the actual oriented round quotient. -/
theorem etaEvenReal_tetrahedralSubdirect_eq_evaluator :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation =
      (tetrahedralInverseLinkEta m hm h3 : ℝ) := by
  rw [etaEvenReal_eq_rationalEta _ _ _ _
    (tetrahedralSubdirectCertificates m H hleft hright hproper hm h3),
    rationalEta_tetrahedralSubdirectWeights]

/-- Reduced real spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEvenReal_tetrahedralSubdirect_eq_evaluator :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation =
      ((tetrahedralInverseLinkEta m hm h3 : ℝ) + 1) / 2 := by
  rw [reducedEtaEvenReal_eq_rationalEta _ _ _ _
    (tetrahedralSubdirectCertificates m H hleft hright hproper hm h3),
    rationalEta_tetrahedralSubdirectWeights]

/-- Real spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEvenReal_opposite_tetrahedralSubdirect_eq_evaluator :
    etaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation.opposite =
      -(tetrahedralInverseLinkEta m hm h3 : ℝ) := by
  rw [etaEvenReal_opposite_eq_rationalEta _ _ _ _
    (tetrahedralSubdirectCertificates m H hleft hright hproper hm h3),
    rationalEta_tetrahedralSubdirectWeights]

/-- Reduced real spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEvenReal_opposite_tetrahedralSubdirect_eq_evaluator :
    reducedEtaEvenReal
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation.opposite =
      (1 - (tetrahedralInverseLinkEta m hm h3 : ℝ)) / 2 := by
  rw [reducedEtaEvenReal_opposite_eq_rationalEta _ _ _ _
    (tetrahedralSubdirectCertificates m H hleft hright hproper hm h3),
    rationalEta_tetrahedralSubdirectWeights]

/-- Complex spectral eta of the actual oriented round quotient. -/
theorem etaEven_tetrahedralSubdirect_eq_evaluator :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation =
      (tetrahedralInverseLinkEta m hm h3 : ℂ) := by
  rw [← etaEvenReal_coe,
    etaEvenReal_tetrahedralSubdirect_eq_evaluator m H hleft hright hproper hm h3]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oriented round quotient. -/
theorem reducedEtaEven_tetrahedralSubdirect_eq_evaluator :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation =
      ((tetrahedralInverseLinkEta m hm h3 : ℂ) + 1) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_tetrahedralSubdirect_eq_evaluator m H hleft hright hproper hm h3]
  push_cast
  rfl

/-- Complex spectral eta of the actual oppositely oriented round quotient. -/
theorem etaEven_opposite_tetrahedralSubdirect_eq_evaluator :
    etaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation.opposite =
      -(tetrahedralInverseLinkEta m hm h3 : ℂ) := by
  rw [← etaEvenReal_coe,
    etaEvenReal_opposite_tetrahedralSubdirect_eq_evaluator m H hleft hright hproper hm h3]
  push_cast
  rfl

/-- Reduced complex spectral eta of the actual oppositely oriented round quotient. -/
theorem reducedEtaEven_opposite_tetrahedralSubdirect_eq_evaluator :
    reducedEtaEven
      (orientedOrthogonalSphereRoundMetric (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3))
      (orthogonalSphereQuotientManifold (tetrahedralSubgroupAction m H)
        (det_tetrahedralSubgroupAction m H)
        (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)).orientation.opposite =
      (1 - (tetrahedralInverseLinkEta m hm h3 : ℂ)) / 2 := by
  rw [← reducedEtaEvenReal_coe,
    reducedEtaEvenReal_opposite_tetrahedralSubdirect_eq_evaluator m H hleft hright hproper hm h3]
  push_cast
  rfl

end RicciFlow.EtaSignature
