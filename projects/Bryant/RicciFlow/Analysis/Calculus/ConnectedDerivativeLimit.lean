/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.PuncturedDerivative

/-! # Functions with derivatives tending locally uniformly to zero on a connected open set -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

/-- Local differential control on compact subsets propagates a limiting equality of
values over the whole connected open set. No convergence of the functions is required. -/
theorem tendsto_sub_of_vanishing_fderiv_on_compacts {U : Set E}
    (ho : IsOpen U) (hc : IsPreconnected U) (W : ι → E → F)
    (hW : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ x ∈ K, DifferentiableAt ℝ (W i) x ∧ ‖fderiv ℝ (W i) x‖ ≤ ε)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Tendsto (fun i => W i y - W i x) l (𝓝 0) := by
  let P := fun a b : E => Tendsto (fun i => W i b - W i a) l (𝓝 0)
  refine hc.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
    have hr' := half_pos hr
    let K := Metric.closedBall a (r / 2)
    have hK : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr')] with b hb
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let c := ε / (‖b - a‖ + 1)
    have hc' : 0 < c := div_pos hε (by positivity)
    filter_upwards [hW K (isCompact_closedBall _ _) hK c hc'] with i hi
    have hh := (convex_closedBall a (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2)
      (Metric.mem_closedBall_self hr'.le) (Metric.ball_subset_closedBall hb)
    rw [dist_zero_right]
    apply hh.trans_lt
    calc
      c * ‖b - a‖ < c * (‖b - a‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hc'
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · intro a b c _ _ _ hab hbc
    simpa only [P, sub_add_sub_cancel, add_zero] using hbc.add hab
  · intro a b _ _ hab
    simpa only [P, neg_sub, neg_zero] using hab.neg

end RicciFlow.Analysis
