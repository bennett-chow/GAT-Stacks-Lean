/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralInverseLinkSpectral

/-! # Exact canonical eta regressions for the inverse-character tetrahedral link -/

namespace RicciFlow.EtaSignature

/-- Exact canonical rational eta at the free parameter `m = 3`. -/
theorem tetrahedralInverseLinkEta_three :
    tetrahedralInverseLinkEta 3 (by decide +kernel) (by decide +kernel) = 89 / 108 := by
  rw [tetrahedralInverseLinkEta_closedFormula]
  decide +kernel

/-- Exact canonical rational eta at the free parameter `m = 9`. -/
theorem tetrahedralInverseLinkEta_nine :
    tetrahedralInverseLinkEta 9 (by decide +kernel) (by decide +kernel) = 161 / 324 := by
  rw [tetrahedralInverseLinkEta_closedFormula]
  decide +kernel

/-- Exact canonical rational eta at the free parameter `m = 15`. -/
theorem tetrahedralInverseLinkEta_fifteen :
    tetrahedralInverseLinkEta 15 (by decide +kernel) (by decide +kernel) = 89 / 540 := by
  rw [tetrahedralInverseLinkEta_closedFormula]
  decide +kernel

/-- Exact canonical rational eta at the free parameter `m = 27`. -/
theorem tetrahedralInverseLinkEta_twenty_seven :
    tetrahedralInverseLinkEta 27 (by decide +kernel) (by decide +kernel) = -487 / 972 := by
  rw [tetrahedralInverseLinkEta_closedFormula]
  decide +kernel

end RicciFlow.EtaSignature
