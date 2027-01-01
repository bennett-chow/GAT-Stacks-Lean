/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Module

/-!
# Compactly supported Lipschitz weights and position vectors

Multiplying the position vector by a compactly supported Lipschitz scalar
function gives a globally Lipschitz vector field. This supplies legitimate
nonsmooth virial tests without assuming global boundedness of the position vector.
-/
open Set
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compactly supported Lipschitz weight times the position vector is globally Lipschitz. -/
theorem HasCompactSupport.exists_lipschitzWith_smul_sub
    {η : E → ℝ} (hηc : HasCompactSupport η) {C : ℝ≥0}
    (hη : LipschitzWith C η) (a : E) :
    ∃ D : ℝ≥0, LipschitzWith D (fun x => η x • (x - a)) := by
  obtain ⟨B, hB⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨R, hRpos, hR⟩ := hηc.isBounded.exists_pos_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg (η 0)).trans (hB 0)
  let D : ℝ := B + (C : ℝ) * (R + ‖a‖)
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hb (x y : E) (hy : η y ≠ 0) :
      ‖η x • (x - a) - η y • (y - a)‖ ≤ D * ‖x - y‖ := by
    have hyR : ‖y - a‖ ≤ R + ‖a‖ := (norm_sub_le y a).trans
      (by gcongr; exact hR y (subset_tsupport η hy))
    have heq : η x • (x - a) - η y • (y - a) =
        η x • (x - y) + (η x - η y) • (y - a) := by module
    rw [heq]
    calc
      _ ≤ ‖η x • (x - y)‖ + ‖(η x - η y) • (y - a)‖ := norm_add_le _ _
      _ = ‖η x‖ * ‖x - y‖ + ‖η x - η y‖ * ‖y - a‖ := by rw [norm_smul, norm_smul]
      _ ≤ B * ‖x - y‖ + ((C : ℝ) * ‖x - y‖) * (R + ‖a‖) := by
        gcongr
        · exact hB x
        · exact hη.norm_sub_le x y
      _ = _ := by dsimp only [D]; ring
  refine ⟨Real.toNNReal D, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal D hD0, dist_eq_norm, dist_eq_norm]
  by_cases hy : η y = 0
  · by_cases hx : η x = 0
    · simp only [hx, hy, zero_smul, sub_self, norm_zero]
      positivity
    · simpa only [norm_sub_rev] using hb y x hx
  · exact hb x y hy
