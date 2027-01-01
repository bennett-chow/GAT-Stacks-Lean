/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedSpectral

/-! # Exact family regressions, including both boundary and mixed parameters -/

namespace RicciFlow.EtaSignature

/-- The actual canonical evaluator at `(m,n) = (2,1)`. -/
theorem parityLinkedEta_two_one :
    parityLinkedEta 2 1 (by decide +kernel) = 1 / 4 := by
  rw [← parityLinkedEtaFast_eq 2 1 (by decide +kernel)]
  decide +kernel

/-- The actual canonical evaluator at `(m,n) = (4,1)`. -/
theorem parityLinkedEta_four_one :
    parityLinkedEta 4 1 (by decide +kernel) = -3 / 8 := by
  rw [← parityLinkedEtaFast_eq 4 1 (by decide +kernel)]
  decide +kernel

/-- The actual canonical evaluator at `(m,n) = (4,3)`. -/
theorem parityLinkedEta_four_three :
    parityLinkedEta 4 3 (by decide +kernel) = 55 / 72 := by
  rw [← parityLinkedEtaFast_eq 4 3 (by decide +kernel)]
  decide +kernel

/-- The actual canonical evaluator at `(m,n) = (6,5)`. -/
theorem parityLinkedEta_six_five :
    parityLinkedEta 6 5 (by decide +kernel) = 251 / 180 := by
  rw [← parityLinkedEtaFast_eq 6 5 (by decide +kernel)]
  decide +kernel

/-- The actual canonical evaluator at `(m,n) = (8,3)`. -/
theorem parityLinkedEta_eight_three :
    parityLinkedEta 8 3 (by decide +kernel) = -17 / 144 := by
  rw [← parityLinkedEtaFast_eq 8 3 (by decide +kernel)]
  decide +kernel

/-- The actual canonical evaluator at `(m,n) = (2,7)`. -/
theorem parityLinkedEta_two_seven :
    parityLinkedEta 2 7 (by decide +kernel) = 33 / 28 := by
  rw [← parityLinkedEtaFast_eq 2 7 (by decide +kernel)]
  decide +kernel

end RicciFlow.EtaSignature
