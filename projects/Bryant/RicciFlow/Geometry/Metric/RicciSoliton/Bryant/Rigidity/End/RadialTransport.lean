/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Integrating the mixed transport estimate on a spherical end

In potential-flow coordinates the angular component of a rotation field has a prescribed
limit. An exponential bound on its radial derivative determines the error from that limit.
The estimates below retain the same exponent and are uniform over any family sharing the
same derivative bound.
-/

open Filter Set Topology

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral of an exponential derivative bound between two levels of the end. -/
theorem norm_sub_le_exp_of_deriv_bound {V V' : ℝ → E} {s t C b : ℝ}
    (hst : s ≤ t) (hb : 0 < b)
    (hV : ∀ r ∈ Icc s t, HasDerivAt V (V' r) r)
    (hbound : ∀ r ∈ Ico s t, ‖V' r‖ ≤ C * Real.exp (-b * r)) :
    ‖V t - V s‖ ≤ C / b * (Real.exp (-b * s) - Real.exp (-b * t)) := by
  let B (r : ℝ) := C / b * (Real.exp (-b * s) - Real.exp (-b * r))
  have hB (r : ℝ) : HasDerivAt B (C * Real.exp (-b * r)) r := by
    have h := ((hasDerivAt_const r (Real.exp (-b * s))).sub
      (((hasDerivAt_id r).const_mul (-b)).exp)).const_mul (C / b)
    convert h using 1
    · rfl
    · change C * Real.exp (-b * r) = C / b * (0 - Real.exp (-b * r) * (-b * 1))
      field_simp
      ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r => V r - V s) (f' := V') (B := B)
    (fun r hr => ((hV r hr).sub_const _).continuousAt.continuousWithinAt)
    (fun r hr => ((hV r ⟨hr.1, hr.2.le⟩).sub_const _).hasDerivWithinAt)
    (by simp [B]) hB hbound (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
  exact h

/-- A prescribed radial limit is approached at the derivative's exponential rate. -/
theorem norm_sub_limit_le_exp_of_deriv_bound {V V' : ℝ → E} {A : E} {s C b : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hlim : Tendsto V atTop (𝓝 A))
    (hV : ∀ r, s ≤ r → HasDerivAt V (V' r) r)
    (hbound : ∀ r, s ≤ r → ‖V' r‖ ≤ C * Real.exp (-b * r)) :
    ‖V s - A‖ ≤ C / b * Real.exp (-b * s) := by
  rw [norm_sub_rev]
  apply le_of_tendsto (hlim.sub_const (V s)).norm
  filter_upwards [eventually_ge_atTop s] with t ht
  apply (norm_sub_le_exp_of_deriv_bound ht hb (fun r hr => hV r hr.1)
    (fun r hr => hbound r hr.1)).trans
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) (div_nonneg hC hb.le)

end BryantBlueprint
