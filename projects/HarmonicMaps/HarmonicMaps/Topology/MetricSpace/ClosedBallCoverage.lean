/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Topology.FixedPoint.Brouwer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Ball coverage by a continuous perturbation of the identity

The fixed-point theorem is the proved theorem in the pinned
DifferentialGeometry dependency, including dimension zero. The containment of
the auxiliary self-map is derived from the displayed uniform error bound.

Source: Chow--Jiang--Naber, working book v68, Chapter6,
`l:reifenberg:continuous_coverage`.
-/
open Set Metric
noncomputable section

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A continuous map on a closed ball uniformly close to its inclusion covers
the correspondingly smaller open ball. No derivative or injectivity is assumed.
The error need not be declared nonnegative: the bound at zero implies that. -/
theorem ball_subset_range_of_continuous_dist_le
    {R ε : ℝ} (hR : 0 < R) (f : closedBall (0 : E) R → E)
    (hf : Continuous f) (hclose : ∀ v, dist (f v) (v : E) ≤ ε) :
    ball (0 : E) (R - ε) ⊆ range f := by
  intro y hy
  have hy' : ‖y‖ < R - ε := by simpa only [mem_ball, dist_zero_right] using hy
  let scale : closedBall (0 : E) 1 → closedBall (0 : E) R := fun v =>
    ⟨R • (v : E), by
      have hv : ‖(v : E)‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using v.property
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_mul_of_nonneg_left hv hR.le).trans_eq (mul_one R)⟩
  have hscale : Continuous scale := by
    exact (continuous_const.smul continuous_subtype_val).subtype_mk _
  let T : closedBall (0 : E) 1 → closedBall (0 : E) 1 := fun v =>
    ⟨R⁻¹ • ((scale v : E) - f (scale v) + y), by
      have hc : ‖(scale v : E) - f (scale v)‖ ≤ ε := by
        simpa only [dist_eq_norm, norm_sub_rev] using hclose (scale v)
      have hey : ε + ‖y‖ ≤ R := by linarith only [hy']
      have hn : ‖(scale v : E) - f (scale v) + y‖ ≤ R := by
        calc
          _ ≤ ‖(scale v : E) - f (scale v)‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ε + ‖y‖ := add_le_add hc (le_refl ‖y‖)
          _ ≤ R := hey
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)]
      exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hR.le)).trans_eq
        (inv_mul_cancel₀ hR.ne')⟩
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    exact continuous_const.smul
      (((continuous_subtype_val.comp hscale).sub (hf.comp hscale)).add continuous_const)
  obtain ⟨v, hv⟩ :=
    DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous T hT
  refine ⟨scale v, ?_⟩
  have heq := congrArg (fun w : closedBall (0 : E) 1 => R • (w : E)) hv
  change R • (R⁻¹ • ((scale v : E) - f (scale v) + y)) = R • (v : E) at heq
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at heq
  change (scale v : E) - f (scale v) + y = (scale v : E) at heq
  have hh : y - f (scale v) = 0 := by
    calc
      y - f (scale v) = ((scale v : E) - f (scale v) + y) - (scale v : E) := by abel
      _ = 0 := by rw [heq, sub_self]
  exact (sub_eq_zero.mp hh).symm

end Metric

end
