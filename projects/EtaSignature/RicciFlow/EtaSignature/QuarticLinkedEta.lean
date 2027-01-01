/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.QuarticLinkedFreeness
import RicciFlow.EtaSignature.ParityLinkedFormula
import RicciFlow.EtaSignature.ActionEquivalence

/-! # Explicit certificates and exact eta of both quartic-linked presentations -/

namespace RicciFlow.EtaSignature

open QuaternionGroup.QuarticLink IndexTheory.SphericalCotangentDefect

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Odd n) (u : (ZMod 4)ˣ)

private theorem effective_card_dvd : Fintype.card (Effective m n hn u) ∣ 4 * m * n := by
  rw [← Nat.card_eq_fintype_card]
  by_cases hm : Even m
  · rw [effective_card_even m n hm hn u]
  · rw [effective_card_odd m n (Nat.not_even_iff_odd.mp hm) hn u]
    exact ⟨2, by ring⟩

/-- Executable weights on the distinct cyclic subgroups of the actual quartic quotient. -/
def quarticLinkedWeights (hcop : (4 * m).Coprime n) : CyclicWeights (Effective m n hn u) :=
  uniformCyclicWeights (Effective m n hn u) (effective_card_dvd m n hn u)
    (ZMod.linkedCrtUnit hcop)

/-- Positive generator/matrix certificates constructed internally through the
explicit equivalence and the accepted quaternion normal forms. -/
noncomputable def quarticLinkedCertificates (hm : Even m) (hcop : (4 * m).Coprime n) :
    CyclicCertificates (quarticLinkedAction m n hn u) (quarticLinkedWeights m n hn u hcop) := by
  apply uniformTorusCertificates _ (quarticLinkedAction_free m n hn u hm hcop) _
    (ZMod.linkedCrtUnit hcop) rfl
  intro g
  rw [quarticLinkedAction_eq_comp m n hn u hm]
  exact exists_parityLinked_torusPower m n hm hcop (evenEquiv m n hm hn u g)

/-- The canonical rational evaluator reads only executable finite cyclic weights. -/
def quarticLinkedEta (hcop : (4 * m).Coprime n) : ℚ :=
  rationalEta (quarticLinkedWeights m n hn u hcop)

/-- The canonical evaluator equals the independently defined intrinsic matrix defect. -/
theorem quarticLinkedEta_eq_cotangentDefect (hm : Even m) (hcop : (4 * m).Coprime n) :
    (quarticLinkedEta m n hn u hcop : ℝ) = cotangentDefect (quarticLinkedAction m n hn u) :=
  rationalEta_eq_cotangentDefect _ _ (quarticLinkedCertificates m n hn u hm hcop)

/-- Reindexing the actual matrices identifies the new and accepted canonical evaluators. -/
theorem quarticLinkedEta_eq_parityLinkedEta (hm : Even m) (hcop : (4 * m).Coprime n) :
    quarticLinkedEta m n hn u hcop = parityLinkedEta m n hcop := by
  have h := quarticLinkedEta_eq_cotangentDefect m n hn u hm hcop
  rw [quarticLinkedAction_eq_comp m n hn u hm, cotangentDefect_comp_equiv,
    ← parityLinkedEta_eq_cotangentDefect m n hm hcop] at h
  exact_mod_cast h

/-- The actual canonical quotient evaluator equals the accepted fast exact algorithm. -/
theorem quarticLinkedEta_eq_fast (hm : Even m) (hcop : (4 * m).Coprime n) :
    quarticLinkedEta m n hn u hcop = parityLinkedEtaFast m n hcop := by
  rw [quarticLinkedEta_eq_parityLinkedEta m n hn u hm hcop,
    parityLinkedEtaFast_eq m n hm hcop]

/-- The exact family formula uses the linked CRT exponent and one full Dedekind sum. -/
theorem quarticLinkedEta_eq_singleDedekind (hm : Even m) (hcop : (4 * m).Coprime n) :
    quarticLinkedEta m n hn u hcop = 1 / 2 -
      2 * DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m * n) := by
  rw [quarticLinkedEta_eq_parityLinkedEta m n hn u hm hcop]
  exact parityLinkedEta_eq_singleDedekind m n hm hcop

/-- Both gluing isomorphisms give the same eta on the exact free parameter domain. -/
theorem quarticLinkedEta_independent_unit (v : (ZMod 4)ˣ) (hm : Even m)
    (hcop : (4 * m).Coprime n) :
    quarticLinkedEta m n hn u hcop = quarticLinkedEta m n hn v hcop := by
  rw [quarticLinkedEta_eq_parityLinkedEta m n hn u hm hcop,
    quarticLinkedEta_eq_parityLinkedEta m n hn v hm hcop]

end RicciFlow.EtaSignature
