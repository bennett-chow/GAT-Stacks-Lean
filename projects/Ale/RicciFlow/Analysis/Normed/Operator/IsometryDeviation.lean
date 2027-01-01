/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Operator deviation of the inverse of a linear isometry -/

namespace LinearIsometryEquiv
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An isometry and its inverse have identical operator distance from identity. -/
theorem norm_symm_sub_id (A : E ≃ₗᵢ[𝕜] E) :
    ‖A.symm.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ =
      ‖A.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ := by
  have h (B : E ≃ₗᵢ[𝕜] E) :
      ‖B.symm.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ ≤
        ‖B.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖B.symm v - v‖ ≤ _
    rw [← B.norm_map (B.symm v - v), map_sub, B.apply_symm_apply, norm_sub_rev]
    exact (B.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E).le_opNorm v
  exact le_antisymm (h A) (by simpa only [symm_symm] using h A.symm)

end LinearIsometryEquiv
