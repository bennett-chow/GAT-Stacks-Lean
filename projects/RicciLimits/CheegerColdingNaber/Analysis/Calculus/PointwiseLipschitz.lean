/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Identification with the classical derivative at differentiability points. -/
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal

/-- At a differentiability point the actual pointwise upper Lipschitz constant
is exactly the operator norm of the derivative. No Lipschitz hypothesis is added. -/
theorem HasFDerivAt.pointwiseLipschitz_eq_norm
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {f' : E →L[ℝ] Y} {x : E} (hf : HasFDerivAt f f' x) :
    pointwiseLipschitz f x = ENNReal.ofReal ‖f'‖ := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hεr : 0 < (ε : ℝ) := hε
    have hevent : ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ (‖f'‖ + ε) * dist x y := by
      filter_upwards [hf.isLittleO.def hεr] with y hy
      rw [dist_comm (f x), dist_comm x, dist_eq_norm, dist_eq_norm]
      calc
        ‖f y - f x‖ = ‖(f y - f x - f' (y - x)) + f' (y - x)‖ := by rw [sub_add_cancel]
        _ ≤ ‖f y - f x - f' (y - x)‖ + ‖f' (y - x)‖ := norm_add_le _ _
        _ ≤ (ε : ℝ) * ‖y - x‖ + ‖f'‖ * ‖y - x‖ := add_le_add hy (f'.le_opNorm _)
        _ = (‖f'‖ + ε) * ‖y - x‖ := by ring
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hevent
    have hb := pointwiseLipschitz_le_of_local_bound f x
      (add_nonneg (norm_nonneg f') ε.coe_nonneg) hr
      (fun y hy => hball (by simpa only [dist_comm] using hy))
    simpa only [ENNReal.ofReal_add (norm_nonneg _) ε.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using hb
  · by_contra hnot
    have hlt := lt_of_not_ge hnot
    obtain ⟨K, hK0, hKlow, hKhigh⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨r, hr, hlocal⟩ := Metric.exists_local_bound_of_pointwise_lt f x hKlow
    have hnorm : ‖f'‖ ≤ K := hf.le_of_lip' hK0 (by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      simpa only [dist_eq_norm, norm_sub_rev] using hlocal y
        (by simpa only [Metric.mem_ball, dist_comm] using hy))
    exact (hKhigh.trans_le (ENNReal.ofReal_le_ofReal hnorm)).false
