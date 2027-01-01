/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkedWeights
import RicciFlow.GroupTheory.CyclicSubgroups.TetrahedralLinked

/-! # Executable cyclic weights and rational evaluation for the C18–T* link -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLink

/-- The accepted finite Möbius/Dedekind evaluator on this canonical quotient. -/
def tetrahedralLinkedEta : ℚ := rationalEta tetrahedralLinkedWeights

/-- Evaluation by the multiset of actual cyclic subgroup orders. -/
theorem tetrahedralLinkedEta_eq_orderSum :
    tetrahedralLinkedEta = -4 / 72 *
      (((FiniteCyclicSubgroups.cyclicCarriers Effective).val.map Finset.card).map
        (DedekindSum.primitiveSumRat 7)).sum := by
  unfold tetrahedralLinkedEta tetrahedralLinkedWeights
  rw [rationalEta_uniformCyclicWeights_eq_orderSum _ _ _ (show
    (tetrahedralLinkedUnit : ZMod 72) = (7 : ℕ) from rfl)]
  rw [show Fintype.card Effective = 72 by
    simpa only [Nat.card_eq_fintype_card] using effective_card]
  rfl

/-- Exact rational eta computed from the seventeen actual cyclic carriers. -/
theorem tetrahedralLinkedEta_eq : tetrahedralLinkedEta = 89 / 108 := by
  rw [tetrahedralLinkedEta_eq_orderSum, FiniteCyclicSubgroups.cyclic_orders_tetrahedral_linked]
  decide +kernel

end RicciFlow.EtaSignature
