/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Relative perturbation of an invertible linear map

The error is measured relative to the specified reference map, so no change
of the source norm or choice of coordinates is needed. This is useful for
coframes when the actual Riemannian norm differs from the model-space norm.
-/

namespace ContinuousLinearMap
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A relative perturbation smaller than one retains an explicit lower bound. -/
theorem norm_reference_le_of_relative_sub_le (f q : E →L[ℝ] F)
    {r : ℝ} (hr : r < 1) (hclose : ∀ v, ‖f v - q v‖ ≤ r * ‖q v‖) (v : E) :
    ‖q v‖ ≤ (1 - r)⁻¹ * ‖f v‖ := by
  have h := norm_sub_norm_le (q v) (f v)
  rw [norm_sub_rev] at h
  have hb : (1 - r) * ‖q v‖ ≤ ‖f v‖ := by linarith [hclose v]
  calc
    ‖q v‖ ≤ ‖f v‖ / (1 - r) := (le_div_iff₀ (sub_pos.mpr hr)).2 (by
      simpa only [mul_comm] using hb)
    _ = (1 - r)⁻¹ * ‖f v‖ := by rw [div_eq_mul_inv, mul_comm]

/-- In finite equal dimensions, a relatively small perturbation of an actual
linear equivalence is bijective. Surjectivity is proved, not assumed. -/
theorem bijective_of_relative_sub_le [FiniteDimensional ℝ E]
    (f : E →L[ℝ] F) (q : E ≃L[ℝ] F)
    {r : ℝ} (hr : r < 1) (hclose : ∀ v, ‖f v - q v‖ ≤ r * ‖q v‖) :
    Function.Bijective f := by
  let : FiniteDimensional ℝ F := q.toLinearEquiv.finiteDimensional
  have hinj : Function.Injective f := by
    intro x y hxy
    apply q.injective
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have h := norm_reference_le_of_relative_sub_le f q.toContinuousLinearMap hr hclose (x - y)
    simpa only [ContinuousLinearEquiv.coe_coe, map_sub, hxy, sub_self, norm_zero, mul_zero]
      using h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    q.toLinearEquiv.finrank_eq).mp hinj⟩

end ContinuousLinearMap
