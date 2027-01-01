/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.L2Norm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence in canonical real L2, with an L2 dominating function. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory.Lp
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Almost-everywhere convergence dominated by a fixed L2 function implies
strong convergence of the canonical L2 classes. -/
theorem tendsto_of_dominated_convergence {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    {B : X → ℝ} (hB : MemLp B 2 μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖u i x‖ ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (v x))) :
    Tendsto u atTop (𝓝 v) := by
  have hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ B x := by
    filter_upwards [ae_all_iff.mpr hbound, hlim] with x hx ht
    exact le_of_tendsto ht.norm (Eventually.of_forall hx)
  have hh := tendsto_integral_of_dominated_convergence
    (F := fun i x => (u i x - v x) ^ 2) (f := fun _ : X => (0 : ℝ))
    (fun x => 4 * B x ^ 2)
    (fun i => ((Lp.memLp (u i)).aestronglyMeasurable.sub
      (Lp.memLp v).aestronglyMeasurable).pow 2)
    (hB.integrable_sq.const_mul 4) (fun i => ?_) ?_
  · have heq (i : ℕ) : ‖u i - v‖ ^ 2 = ∫ x, (u i x - v x) ^ 2 ∂μ := by
      rw [Lp.norm_sq_eq_integral_sq]
      exact integral_congr_ae ((Lp.coeFn_sub (u i) v).fun_comp fun t => t ^ 2)
    have hn : Tendsto (fun i => ‖u i - v‖ ^ 2) atTop (𝓝 0) := by
      simpa only [heq, Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), integral_zero] using hh
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hn.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with i hi
    have hi' : ‖u i - v‖ < ε := (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hi
    rw [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]
    exact hi'
  · filter_upwards [hbound i, hv] with x hx hy
    have hb : 0 ≤ B x := (norm_nonneg (u i x)).trans hx
    have hd : ‖u i x - v x‖ ≤ 2 * B x :=
      (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hs := pow_le_pow_left₀ (norm_nonneg (u i x - v x)) hd 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hs
  · exact hlim.mono fun x hx => by
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using (hx.sub_const (v x)).pow 2
end MeasureTheory.Lp
