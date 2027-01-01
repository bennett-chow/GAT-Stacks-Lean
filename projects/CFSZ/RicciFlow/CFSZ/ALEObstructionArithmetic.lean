/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The numerical contradiction in the Ricci-flat ALE obstruction

These lemmas verify the final arithmetic only. The eta values, actual spherical
actions, CGB, and the ALE signature formula remain separate geometric obligations.
The parameter `m` corresponds to the binary dihedral group of order `8 * m`.
-/

namespace RicciFlow.CFSZ

/-- The binary dihedral eta value exceeds the upper bound allowed when `b₂ = 0`. -/
theorem binaryDihedral_eta_exceeds_bound {m : ℝ} (hm : 1 ≤ m) :
    (2 / 3 : ℝ) * (1 - 1 / (8 * m)) < (8 * m ^ 2 + 1) / (12 * m) := by
  have hm0 : 0 < m := by linarith
  apply (lt_div_iff₀ (by positivity : 0 < 12 * m)).mpr
  have heq : (2 / 3 : ℝ) * (1 - 1 / (8 * m)) * (12 * m) = 8 * m - 1 := by
    field_simp
    ring
  rw [heq]
  nlinarith [sq_nonneg (m - 1)]

/-- The binary icosahedral eta value exceeds the same topological upper bound. -/
theorem binaryIcosahedral_eta_exceeds_bound :
    (2 / 3 : ℝ) * (1 - 1 / 120) < 361 / 180 := by
  norm_num

/-- Abstract numerical consequence of the Ricci-flat ALE Hitchin--Thorpe inequality. -/
theorem eta_le_of_signature_zero {chi eta q : ℝ}
    (hchi : chi ≤ 1) (hHT : |eta| ≤ (2 / 3 : ℝ) * (chi - 1 / q)) :
    |eta| ≤ (2 / 3 : ℝ) * (1 - 1 / q) := by
  linarith

end RicciFlow.CFSZ
