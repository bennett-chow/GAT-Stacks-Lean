/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-! # Angular oscillation of functions with bounded derivative on a punctured ball

A uniformly bounded derivative on a punctured ball in dimension at least two
forces the difference of the values on two shrinking rays to tend to zero.
The function may have an arbitrary value at the puncture. This form is useful
for a parallel vector field defined only on the regular part of an orbifold.
-/
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Values on any two rays approach one another. On a ball about a nonzero
direction the ordinary mean value theorem applies after dilation. The
punctured vector space is connected, so these local comparisons compose. -/
theorem tendsto_sub_rays_of_bounded_fderiv (hdim : 1 < Module.rank ℝ E) (f : E → F)
    {R C : ℝ} (hR : 0 < R)
    (hder : ∀ z : E, z ≠ 0 → ‖z‖ < R → DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ C)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun r : ℝ => f (r • y) - f (r • x)) (𝓝[>] 0) (𝓝 0) := by
  let P (a b : E) := Tendsto (fun r : ℝ => f (r • b) - f (r • a)) (𝓝[>] 0) (𝓝 0)
  have hc := (isConnected_compl_singleton_of_one_lt_rank hdim (0 : E)).isPreconnected
  refine hc.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    have ha₀ : a ≠ 0 := ha
    have ha' := norm_pos_iff.mpr ha₀
    let δ := ‖a‖ / 2
    have hδ : 0 < δ := half_pos ha'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)] with b hb
    have hdr : Tendsto (fun r : ℝ => r * (‖a‖ + δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_id.mul_const (‖a‖ + δ)).continuousAt (x := (0 : ℝ))))
    have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, r * (‖a‖ + δ) < R := hdr.eventually_lt_const hR
    apply squeeze_zero_norm' (a := fun r : ℝ => C * (r * ‖b - a‖))
    · filter_upwards [self_mem_nhdsWithin, hbound] with r hr hsmall
      have hr' : 0 < r := hr
      let U := Metric.ball (r • a) (r * δ)
      have hU (z : E) (hz : z ∈ U) := by
        have hz' : dist z (r • a) < r * δ := hz
        have hra : ‖r • a‖ = r * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hr'.le]
        have hn : z ≠ 0 := by
          intro he
          rw [he, dist_zero_left, hra] at hz'
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (half_le_self ha'.le) hr'.le)) hz'
        have hu := dist_triangle z (r • a) 0
        rw [dist_zero_right, dist_zero_right, hra] at hu
        exact hder z hn (by rw [mul_add] at hsmall; linarith)
      have hb' : r • b ∈ U := by
        change dist (r • b) (r • a) < r * δ
        rw [dist_smul₀, Real.norm_of_nonneg hr'.le]
        exact mul_lt_mul_of_pos_left hb hr'
      have h := (convex_ball (r • a) (r * δ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hU z hz).1) (fun z hz => (hU z hz).2)
        (Metric.mem_ball_self (mul_pos hr' hδ)) hb'
      simpa only [← smul_sub, norm_smul, Real.norm_of_nonneg hr'.le] using h
    · have ht : Continuous (fun r : ℝ => C * (r * ‖b - a‖)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (ht.continuousAt (x := (0 : ℝ)))
  · intro a b c _ _ _ hab hbc
    simpa only [P, sub_add_sub_cancel, add_zero] using hbc.add hab
  · intro a b _ _ hab
    simpa only [P, neg_sub, neg_zero] using hab.neg

end RicciFlow.Analysis
