/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.Rationality
import RicciFlow.EtaSignature.UniversalExamples

/-! # Regressions for certificates supplied by the arbitrary-real existence theorem -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

private theorem exists_matching_certificates {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)
    (reference : CyclicWeights G) (c : CyclicCertificates ρ reference) :
    ∃ q : CyclicWeights G, Nonempty (CyclicCertificates ρ q) ∧
      rationalEta q = rationalEta reference := by
  obtain ⟨q, ⟨cq⟩⟩ := exists_cyclicCertificates ρ hdet hfree
  exact ⟨q, ⟨cq⟩, rationalEta_choice_independent ρ q reference cq c⟩

/-- The subgroup existence theorem includes the trivial subgroup of any free action. -/
theorem exists_cyclicRestrictionCertificate_bot {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1) :
    ∃ q : (ZMod (Nat.card (⊥ : Subgroup G)))ˣ,
      Nonempty (CyclicRestrictionCertificate ρ ⊥ (Nat.card (⊥ : Subgroup G)) q) :=
  exists_cyclicRestrictionCertificate ρ hdet hfree ⊥

/-- The general existence theorem supplies a family agreeing with the exact lens value. -/
theorem exists_cyclicCertificates_lens_one_one :
    ∃ q : CyclicWeights (Multiplicative (ZMod 1)),
      Nonempty (CyclicCertificates (lensAction 1 (1 : (ZMod 1)ˣ)) q) ∧
        rationalEta q = 0 := by
  obtain ⟨q, c, h⟩ := exists_matching_certificates (lensAction 1 (1 : (ZMod 1)ˣ))
    (det_lensAction 1 (1 : (ZMod 1)ˣ))
    (lensAction_free 1 (1 : (ZMod 1)ˣ) (1 : (ZMod 1)ˣ).isUnit)
    (lensCyclicWeights 1 (1 : (ZMod 1)ˣ)) (lensCyclicCertificates 1 (1 : (ZMod 1)ˣ))
  exact ⟨q, c, h.trans rationalEta_lens_one_one⟩

/-- The general existence theorem supplies a family agreeing with the exact lens value. -/
theorem exists_cyclicCertificates_lens_two_one :
    ∃ q : CyclicWeights (Multiplicative (ZMod 2)),
      Nonempty (CyclicCertificates (lensAction 2 (1 : (ZMod 2)ˣ)) q) ∧
        rationalEta q = 0 := by
  obtain ⟨q, c, h⟩ := exists_matching_certificates (lensAction 2 (1 : (ZMod 2)ˣ))
    (det_lensAction 2 (1 : (ZMod 2)ˣ))
    (lensAction_free 2 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ).isUnit)
    (lensCyclicWeights 2 (1 : (ZMod 2)ˣ)) (lensCyclicCertificates 2 (1 : (ZMod 2)ˣ))
  exact ⟨q, c, h.trans rationalEta_lens_two_one⟩

/-- The general existence theorem supplies a family agreeing with the exact lens value. -/
theorem exists_cyclicCertificates_lens_three_one :
    ∃ q : CyclicWeights (Multiplicative (ZMod 3)),
      Nonempty (CyclicCertificates (lensAction 3 (1 : (ZMod 3)ˣ)) q) ∧
        rationalEta q = -2 / 9 := by
  obtain ⟨q, c, h⟩ := exists_matching_certificates (lensAction 3 (1 : (ZMod 3)ˣ))
    (det_lensAction 3 (1 : (ZMod 3)ˣ))
    (lensAction_free 3 (1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ).isUnit)
    (lensCyclicWeights 3 (1 : (ZMod 3)ˣ)) (lensCyclicCertificates 3 (1 : (ZMod 3)ˣ))
  exact ⟨q, c, h.trans rationalEta_lens_three_one⟩

/-- The general existence theorem supplies a family agreeing with the exact lens value. -/
theorem exists_cyclicCertificates_lens_seven_two :
    ∃ q : CyclicWeights (Multiplicative (ZMod 7)),
      Nonempty (CyclicCertificates (lensAction 7 (lensUnitTwoSeven : (ZMod 7)ˣ)) q) ∧
        rationalEta q = -2 / 7 := by
  obtain ⟨q, c, h⟩ := exists_matching_certificates (lensAction 7 (lensUnitTwoSeven : (ZMod 7)ˣ))
    (det_lensAction 7 (lensUnitTwoSeven : (ZMod 7)ˣ))
    (lensAction_free 7 (lensUnitTwoSeven : (ZMod 7)ˣ) (lensUnitTwoSeven : (ZMod 7)ˣ).isUnit)
    (lensCyclicWeights 7 (lensUnitTwoSeven : (ZMod 7)ˣ))
    (lensCyclicCertificates 7 (lensUnitTwoSeven : (ZMod 7)ˣ))
  exact ⟨q, c, h.trans rationalEta_lens_seven_two⟩

/-- The general existence theorem supplies a family agreeing with the exact lens value. -/
theorem exists_cyclicCertificates_lens_twelve_five :
    ∃ q : CyclicWeights (Multiplicative (ZMod 12)),
      Nonempty (CyclicCertificates (lensAction 12 (lensUnitFiveTwelve : (ZMod 12)ˣ)) q) ∧
        rationalEta q = 1 / 18 := by
  obtain ⟨q, c, h⟩ := exists_matching_certificates (lensAction 12 (lensUnitFiveTwelve : (ZMod 12)ˣ))
    (det_lensAction 12 (lensUnitFiveTwelve : (ZMod 12)ˣ))
    (lensAction_free 12 (lensUnitFiveTwelve : (ZMod 12)ˣ) (lensUnitFiveTwelve : (ZMod 12)ˣ).isUnit)
    (lensCyclicWeights 12 (lensUnitFiveTwelve : (ZMod 12)ˣ))
    (lensCyclicCertificates 12 (lensUnitFiveTwelve : (ZMod 12)ˣ))
  exact ⟨q, c, h.trans rationalEta_lens_twelve_five⟩

/-- The general existence theorem also supplies all four overlapping Q8 subgroup certificates. -/
theorem exists_cyclicCertificates_quaternion_two :
    ∃ q : CyclicWeights (QuaternionGroup 2),
      Nonempty (CyclicCertificates (quaternionRightAction.comp (binaryDihedralRep 2)) q) ∧
        rationalEta q = 3 / 4 := by
  obtain ⟨q, c, h⟩ := exists_matching_certificates
    (quaternionRightAction.comp (binaryDihedralRep 2))
    (det_quaternionRightAction_comp (binaryDihedralRep 2))
    (quaternionRightAction_comp_free _ (binaryDihedralRep_injective 2))
    quaternionCyclicWeights quaternionCyclicCertificates
  exact ⟨q, c, h.trans rationalEta_quaternion_two⟩

end RicciFlow.EtaSignature
