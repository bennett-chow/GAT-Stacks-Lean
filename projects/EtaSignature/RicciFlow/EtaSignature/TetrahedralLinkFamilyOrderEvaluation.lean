/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyEvaluation
import RicciFlow.GroupTheory.CyclicSubgroups.OrderCount

/-! # A proved element-order shortcut for the canonical cyclic evaluator -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLinkFamily FiniteCyclicSubgroups

/-- An equivalent executable formula uses one divisor search per element and
weights it by the reciprocal of its number of cyclic generators. -/
def tetrahedralLinkFamilyEtaByOrders (n : ℕ) [NeZero n] : ℚ :=
  -4 / (72 * n) *
    (((Finset.univ.erase 1 : Finset (Effective n)).val.map FiniteGroup.computableOrder).map
      (fun d => DedekindSum.primitiveSumRat (6 * n + 1) d / d.totient)).sum

/-- The shortcut is exactly the original distinct-cyclic-carrier evaluator. -/
theorem tetrahedralLinkFamilyEta_eq_byOrders (n : ℕ) [NeZero n] (hn : Odd n) :
    tetrahedralLinkFamilyEta n hn = tetrahedralLinkFamilyEtaByOrders n := by
  rw [tetrahedralLinkFamilyEta_eq_orderSum]
  unfold tetrahedralLinkFamilyEtaByOrders
  congr 1
  simp only [Multiset.map_map]
  change (∑ s ∈ cyclicCarriers (Effective n), DedekindSum.primitiveSumRat (6 * n + 1) s.card) = _
  rw [sum_card_eq_sum_order_div_totient]
  rfl

end RicciFlow.EtaSignature
