/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Normed.Operator.RelativePerturbation
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Sharp bounds for an invertible perturbation of the identity -/

namespace ContinuousLinearEquiv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original norm controls a near-identity map, its actual inverse, and
the inverse's deviation from the identity. This includes the zero space. -/
theorem norm_bounds_of_sub_id_le (e : E ≃L[ℝ] E) {δ : ℝ} (hδ : δ < 1)
    (hclose : ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ δ) :
    ‖e.toContinuousLinearMap‖ ≤ 1 + δ ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹ ∧
      ‖e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ δ / (1 - δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hclose
  have he : ‖e.toContinuousLinearMap‖ ≤ 1 + δ := by
    calc
      _ ≤ ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ +
          ‖ContinuousLinearMap.id ℝ E‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)
            (ContinuousLinearMap.id ℝ E)
      _ ≤ δ + 1 := add_le_add hclose ContinuousLinearMap.norm_id_le
      _ = _ := add_comm _ _
  have hs : ‖e.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hh := ContinuousLinearMap.norm_reference_le_of_relative_sub_le
      e.toContinuousLinearMap (ContinuousLinearMap.id ℝ E) hδ
      (fun v => (ContinuousLinearMap.le_opNorm
        (e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) v).trans
        (mul_le_mul_of_nonneg_right hclose (norm_nonneg v))) (e.symm x)
    simpa only [coe_coe, ContinuousLinearMap.id_apply, apply_symm_apply] using hh
  refine ⟨he, hs, ?_⟩
  have hid : e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E =
      -((e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).comp
        e.symm.toContinuousLinearMap) := by
    ext x
    change e.symm x - x = -(e (e.symm x) - e.symm x)
    rw [apply_symm_apply, neg_sub]
  rw [hid, norm_neg]
  calc
    _ ≤ ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ *
        ‖e.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ δ * (1 - δ)⁻¹ := mul_le_mul hclose hs (norm_nonneg _) hδ0
    _ = _ := (div_eq_mul_inv _ _).symm

end ContinuousLinearEquiv
