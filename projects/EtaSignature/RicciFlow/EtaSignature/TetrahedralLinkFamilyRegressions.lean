/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyOne
import RicciFlow.EtaSignature.TetrahedralLinkFamilyOrderEvaluation
import RicciFlow.GroupTheory.CyclicSubgroups.TetrahedralLinkThree
import RicciFlow.GroupTheory.CyclicSubgroups.TetrahedralLinkFive

/-! # Exact regressions for the general linked tetrahedral family -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLinkFamily FiniteCyclicSubgroups

/-- Count the actual distinct cyclic subgroups through their proved generator partition. -/
theorem tetrahedralLinkFamily_cyclic_count_three :
    (cyclicCarriers (Effective 3)).card = 22 := by
  have h : ((cyclicCarriers (Effective 3)).card : ℚ) = 22 := by
    rw [card_cyclicCarriers_eq_sum_inv_totient, element_orders_three]
    decide +kernel
  exact_mod_cast h

/-- Exact rational evaluation on the actual effective quotient. -/
theorem tetrahedralLinkFamilyEta_three :
    tetrahedralLinkFamilyEta 3 (by decide) = 161 / 324 := by
  rw [tetrahedralLinkFamilyEta_eq_byOrders]
  unfold tetrahedralLinkFamilyEtaByOrders
  rw [element_orders_three]
  decide +kernel

/-- Count the actual distinct cyclic subgroups through their proved generator partition. -/
theorem tetrahedralLinkFamily_cyclic_count_five :
    (cyclicCarriers (Effective 5)).card = 35 := by
  have h : ((cyclicCarriers (Effective 5)).card : ℚ) = 35 := by
    rw [card_cyclicCarriers_eq_sum_inv_totient, element_orders_five]
    decide +kernel
  exact_mod_cast h

/-- Exact rational evaluation on the actual effective quotient. -/
theorem tetrahedralLinkFamilyEta_five :
    tetrahedralLinkFamilyEta 5 (by decide) = 89 / 540 := by
  rw [tetrahedralLinkFamilyEta_eq_byOrders]
  unfold tetrahedralLinkFamilyEtaByOrders
  rw [element_orders_five]
  decide +kernel

end RicciFlow.EtaSignature
