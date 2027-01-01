/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-! Sharp squared dual energy on a dense linear subspace. No attainment
inside the dense subspace is asserted. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace RicciFlow.Analysis

variable {V F : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Restricting the unit-energy competitors to a dense linear subspace does
not change the sharp squared dual coefficient. -/
theorem isLUB_sq_inner_dense_unit_energy (J : V →ₗ[ℝ] F) (hJ : DenseRange J) (z : F) :
    IsLUB {r : ℝ | ∃ v : V, ‖J v‖ ^ 2 ≤ 1 ∧ r = ⟪z, J v⟫_ℝ ^ 2} (‖z‖ ^ 2) := by
  constructor
  · rintro r ⟨v, hv, rfl⟩
    have h := real_inner_mul_inner_self_le z (J v)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [sq_nonneg ‖z‖]
  · intro C hC
    have hC0 : 0 ≤ C := hC ⟨0, by simp, by simp⟩
    have hb (v : V) : ⟪z, J v⟫_ℝ ^ 2 ≤ C * ‖J v‖ ^ 2 := by
      by_cases hz : J v = 0
      · simp [hz]
      · have hn : ‖J v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        have hp : 0 < ‖J v‖ := norm_pos_iff.mpr hz
        have hunit : ‖J ((‖J v‖)⁻¹ • v)‖ ^ 2 ≤ 1 := by
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
            inv_mul_cancel₀ hn]
          norm_num
        have h := hC ⟨(‖J v‖)⁻¹ • v, hunit, rfl⟩
        rw [map_smul, real_inner_smul_right] at h
        have he : ((‖J v‖)⁻¹ * ⟪z, J v⟫_ℝ) ^ 2 * ‖J v‖ ^ 2 = ⟪z, J v⟫_ℝ ^ 2 := by
          field_simp
        exact he ▸ mul_le_mul_of_nonneg_right h (sq_nonneg ‖J v‖)
    have hall (u : F) : ⟪z, u⟫_ℝ ^ 2 ≤ C * ‖u‖ ^ 2 := by
      refine hJ.induction_on u ?_ hb
      exact isClosed_le ((continuous_const.inner continuous_id).pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    have hz := hall z
    rw [real_inner_self_eq_norm_sq] at hz
    by_cases hzero : ‖z‖ = 0
    · simpa only [hzero, zero_pow (by decide : 2 ≠ 0)] using hC0
    · have hp : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hzero
      nlinarith

/-- Supremum form of the sharp dual energy on dense linear competitors. -/
theorem sSup_sq_inner_dense_unit_energy (J : V →ₗ[ℝ] F) (hJ : DenseRange J) (z : F) :
    sSup {r : ℝ | ∃ v : V, ‖J v‖ ^ 2 ≤ 1 ∧ r = ⟪z, J v⟫_ℝ ^ 2} = ‖z‖ ^ 2 :=
  (isLUB_sq_inner_dense_unit_energy J hJ z).csSup_eq ⟨0, 0, by simp, by simp⟩

end RicciFlow.Analysis
