/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.OctahedralLinkedSpectral

/-! # Exact rational regressions on the actual linked quotient evaluator -/

namespace RicciFlow.EtaSignature

/-- Exact canonical eta at positive parameter 1. -/
theorem octahedralLinkedEta_one :
    octahedralLinkedEta 1 (by decide +kernel) = 121 / 72 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

/-- Exact canonical eta at positive parameter 5. -/
theorem octahedralLinkedEta_five :
    octahedralLinkedEta 5 (by decide +kernel) = 409 / 360 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

/-- Exact canonical eta at positive parameter 7. -/
theorem octahedralLinkedEta_seven :
    octahedralLinkedEta 7 (by decide +kernel) = 265 / 504 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

/-- Exact canonical eta at positive parameter 11. -/
theorem octahedralLinkedEta_eleven :
    octahedralLinkedEta 11 (by decide +kernel) = -23 / 792 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

/-- Exact canonical eta at positive parameter 13. -/
theorem octahedralLinkedEta_thirteen :
    octahedralLinkedEta 13 (by decide +kernel) = 1273 / 936 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

/-- Exact canonical eta at positive parameter 17. -/
theorem octahedralLinkedEta_seventeen :
    octahedralLinkedEta 17 (by decide +kernel) = 985 / 1224 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

/-- Exact canonical eta at positive parameter 25. -/
theorem octahedralLinkedEta_twentyFive :
    octahedralLinkedEta 25 (by decide +kernel) = 1849 / 1800 := by
  rw [octahedralLinkedEta_eq]
  decide +kernel

end RicciFlow.EtaSignature
