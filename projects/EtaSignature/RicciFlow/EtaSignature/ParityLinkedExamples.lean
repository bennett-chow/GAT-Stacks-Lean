/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedEta
import RicciFlow.GroupTheory.CyclicSubgroups.ParityLinked

/-! # Exact rational eta values of genuine linked two-sided actions -/

namespace RicciFlow.EtaSignature

/-- The order-24 effective C8–Q12 parity link has signature eta 19/36. -/
theorem parityLinkedEta_two_three :
    parityLinkedEta 2 3 (by decide +kernel) = 19 / 36 := by
  rw [parityLinkedEta_eq_orderSum, FiniteCyclicSubgroups.cyclic_orders_parity_two_three]
  have hQ : ZMod.linkedCrtExponent (show (4 * 2).Coprime 3 by decide +kernel) = 5 := by
    decide +kernel
  rw [hQ]
  decide +kernel

/-- The order-40 effective C8–Q20 parity link has signature eta 17/20. -/
theorem parityLinkedEta_two_five :
    parityLinkedEta 2 5 (by decide +kernel) = 17 / 20 := by
  rw [parityLinkedEta_eq_orderSum, FiniteCyclicSubgroups.cyclic_orders_parity_two_five]
  have hQ : ZMod.linkedCrtExponent (show (4 * 2).Coprime 5 by decide +kernel) = 29 := by
    decide +kernel
  rw [hQ]
  decide +kernel

end RicciFlow.EtaSignature
