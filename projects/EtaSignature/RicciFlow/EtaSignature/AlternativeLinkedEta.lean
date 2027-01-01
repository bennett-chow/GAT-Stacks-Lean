/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.AlternativeLinkedFreeness
import RicciFlow.GroupTheory.Quaternion.AlternativeLinkCard
import RicciFlow.EtaSignature.QuaternionProductFormula
import RicciFlow.EtaSignature.ActionEquivalence

/-! # Explicit certificates and exact eta of both alternative quaternion links -/

namespace RicciFlow.EtaSignature

open QuaternionGroup.AlternativeLink IndexTheory.SphericalCotangentDefect

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n) (ε : ZMod 2)

private theorem effective_card_dvd :
    Fintype.card (Effective m n hn ε) ∣ m * Fintype.card (QuaternionGroup n) := by
  rw [← Nat.card_eq_fintype_card, QuaternionGroup.card]
  by_cases hm : Even m
  · rw [effective_card_even m n hm hn ε]
    exact ⟨2, by ring⟩
  · rw [effective_card_odd m n (Nat.not_even_iff_odd.mp hm) hn ε]
    exact dvd_of_eq (by ring)

/-- Executable weights on the distinct cyclic subgroups of the actual alternative quotient. -/
def alternativeLinkedWeights (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    CyclicWeights (Effective m n hn ε) :=
  uniformCyclicWeights (Effective m n hn ε) (effective_card_dvd m n hn ε)
    (ZMod.signedCrtUnit hcop)

/-- Positive generator/matrix certificates, constructed internally using the
explicit inverse and the accepted quaternion normal forms. -/
noncomputable def alternativeLinkedCertificates
    (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    CyclicCertificates (alternativeLinkedAction m n hn ε)
      (alternativeLinkedWeights m n hn ε hcop) := by
  apply uniformTorusCertificates _ (alternativeLinkedAction_free m n hn ε hcop) _
    (ZMod.signedCrtUnit hcop) rfl
  intro g
  have hm : Odd m := (hcop.of_dvd_right
    (by rw [QuaternionGroup.card]; omega)).odd_of_right
  rw [alternativeLinkedAction_eq_comp m n hn ε hm]
  exact exists_circleProduct_torusPower m (binaryDihedralRep n) hcop
    (oddEquiv m n hm hn ε g)

/-- The canonical rational evaluator reads only executable finite cyclic weights. -/
def alternativeLinkedEta (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) : ℚ :=
  rationalEta (alternativeLinkedWeights m n hn ε hcop)

/-- The canonical evaluator equals the independently defined intrinsic matrix defect. -/
theorem alternativeLinkedEta_eq_cotangentDefect
    (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    (alternativeLinkedEta m n hn ε hcop : ℝ) =
      cotangentDefect (alternativeLinkedAction m n hn ε) :=
  rationalEta_eq_cotangentDefect _ _ (alternativeLinkedCertificates m n hn ε hcop)

/-- Reindexing the actual matrices identifies the new and accepted canonical evaluators. -/
theorem alternativeLinkedEta_eq_circleProductEta
    (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    alternativeLinkedEta m n hn ε hcop = circleProductEta m (QuaternionGroup n) hcop := by
  have hm : Odd m := (hcop.of_dvd_right
    (by rw [QuaternionGroup.card]; omega)).odd_of_right
  have h := alternativeLinkedEta_eq_cotangentDefect m n hn ε hcop
  rw [alternativeLinkedAction_eq_comp m n hn ε hm, cotangentDefect_comp_equiv,
    ← circleProductEta_eq_cotangentDefect m (binaryDihedralRep n)
      (binaryDihedralRep_injective n) hcop] at h
  exact_mod_cast h

/-- The actual canonical quotient evaluator equals the fast exact algorithm. -/
theorem alternativeLinkedEta_eq_fast (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    alternativeLinkedEta m n hn ε hcop = quaternionProductEtaFast m n hcop := by
  rw [alternativeLinkedEta_eq_circleProductEta m n hn ε hcop, quaternionProductEtaFast_eq]

/-- The exact family formula uses one full Dedekind sum and the signed CRT exponent. -/
theorem alternativeLinkedEta_eq_singleDedekind
    (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    alternativeLinkedEta m n hn ε hcop = 1 / 2 -
      2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m * n) := by
  rw [alternativeLinkedEta_eq_circleProductEta m n hn ε hcop]
  exact circleProductEta_quaternion_eq_singleDedekind m n hcop

/-- Both alternative characters give the same eta on the exact free parameter domain. -/
theorem alternativeLinkedEta_independent_character (ε' : ZMod 2)
    (hcop : m.Coprime (Fintype.card (QuaternionGroup n))) :
    alternativeLinkedEta m n hn ε hcop = alternativeLinkedEta m n hn ε' hcop := by
  rw [alternativeLinkedEta_eq_circleProductEta m n hn ε hcop,
    alternativeLinkedEta_eq_circleProductEta m n hn ε' hcop]

end RicciFlow.EtaSignature
