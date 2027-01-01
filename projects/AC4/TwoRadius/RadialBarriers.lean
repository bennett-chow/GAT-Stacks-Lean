import TwoRadius.Boundary

open Set Filter Topology
namespace TwoRadius.Orbit
open Formula

namespace BoundaryData
variable {g : Profile} {Z : ℝ → ℝ} (h : BoundaryData g Z) (o : Equations g)

include h o

/-- Lemma st:first, the strict lower barrier for the horizontal radius. -/
theorem first_barrier {s : ℝ} (hs : 0 < s) : 4 < g.value D s := by
  obtain ⟨sf,m⟩ := h.comparisonField o
  have pos := positiveBarrier (y := g.value y₄) m (k := 0) le_rfl h.regular_first.continuous
    (fun t ht => (o.hasDerivAt y₄ ht).differentiableAt)
    (h.continuous_barrierFlux h.regular_first)
    (fun t ht => o.firstBarrierFlux ht)
    (fun t ht => by nlinarith [h.upper_x t ht, sq_nonneg (deriv g.a t)])
    (fun _ => ⟨sub_nonneg.mpr h.bolt_size.1,(h.zero_barrierFlux _).le⟩)
    h.end_first (by
      filter_upwards [h.end_D.eventually_gt_atTop 4] with t ht
      exact sub_pos.mpr ht) s hs
  exact sub_pos.mp pos

theorem sum_positive {s : ℝ} (hs : 0 < s) : 0 < g.α s+g.β s := by
  have hh := positive_of_decreasing_to_zero (F := g.value sumFlux) (fun t ht => by
    rw [(o.derivative_sumFlux ht).deriv]
    have hd := h.first_barrier o ht
    exact mul_neg_of_pos_of_neg (o.w_pos t ht) (sub_neg.mpr
      ((div_lt_one (by linarith : 0 < g.value D t)).2 hd))) h.end_sum hs
  exact pos_of_mul_pos_right hh (o.w_pos s hs).le

theorem shape_sum {s : ℝ} (hs : 0 < s) :
    0 < g.value u s + 2*g.value x s*Z s := by
  rw [h.interior_z s hs, ← o.orbit_sum_relation hs]
  exact mul_pos (o.b_pos s hs) (h.sum_positive o hs)

theorem small_x_of_negative {s : ℝ} (hs : 0 < s) (hz : Z s < -1) :
    g.value x s < 1/3 := by
  nlinarith only [h.shape_sum o hs,(h.shape s hs).2,
    mul_pos (x_pos o hs) (show 0 < -1-Z s by linarith)]

private theorem second_on_tail {sf k : ℝ} (m : ComparisonField g.w g.e sf) (hk : 0 ≤ k)
    (hin : k < sf → 0 ≤ g.value yH k ∧ wronskian g.w g.e (g.value yH) k ≤ 0) :
    ∀ s, k < s → barrier (g.value x s) < g.value D s := by
  have hout : ∀ᶠ s in atTop, 0 < g.value yH s := by
    filter_upwards [h.end_D.eventually_gt_atTop 6, eventually_gt_atTop (0 : ℝ)] with s hd hs
    rw [Equations.value_yH]
    have hx := x_pos o hs
    have hx' := h.upper_x s hs
    unfold barrier
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx'.le)]
  intro s hs
  have hy := positiveBarrier m hk h.regular_second.continuous
    (fun t ht => (o.hasDerivAt yH ht).differentiableAt)
    ((h.continuous_barrierFlux h.regular_second).mono (Ici_subset_Ici.mpr hk))
    (fun t ht => o.secondBarrierFlux (hk.trans_lt ht))
    (fun t ht => barrierSource_pos (h.first_barrier o (hk.trans_lt ht))
      (x_pos o (hk.trans_lt ht)) (h.upper_x t (hk.trans_lt ht)) (h.shape t (hk.trans_lt ht)).1)
    hin h.end_second hout s hs
  rwa [Equations.value_yH, sub_pos] at hy

/-- Starting point for the potential comparison. If the bolt is below H, the
first down-crossing of z gives both the value and the sign of the initial flux. -/
theorem second_barrier {t : ℝ} (ht : 0 < t) (hneg : nodal Z t < 0) :
    ∃ k, 0 ≤ k ∧ k ≤ t ∧ 0 < nodal Z k ∧
      ∀ s, k < s → barrier (g.value x s) < g.value D s := by
  obtain ⟨sf,m⟩ := h.comparisonField o
  by_cases h₀ : barrier 0 ≤ g.value D 0
  · refine ⟨0,le_rfl,ht.le,?_,h.second_on_tail o m le_rfl (fun _ => ⟨?_,(h.zero_barrierFlux _).le⟩)⟩
    · unfold nodal; rw [h.bolt_z]; linarith [h.bolt_size.2]
    · rw [Equations.value_yH,h.x_zero]; exact sub_nonneg.mpr h₀
  · have hz₀ : 0 < Z 0 := by rw [h.bolt_z]; unfold barrier at h₀; linarith
    have hn : Z t < -1 := by unfold nodal at hneg; linarith
    obtain ⟨k,hk,hkt,hzk,hdz⟩ := firstDownZero ht h.regular_z.continuous hz₀
      (by linarith) (fun s _ => h.regular_z.differentiable (by norm_num) s)
    refine ⟨k,hk.le,hkt.le,by simp [nodal,hzk],h.second_on_tail o m hk.le ?_⟩
    intro hkf
    have hmono : StrictMonoOn (g.value x) (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _) h.regular_x.continuous.continuousOn
      rw [interior_Ioi]; exact fun s hs => h.increasing_x o hs
    have hsmall := (hmono hk ht hkt).trans (h.small_x_of_negative o ht hn)
    have hzk' : g.value z k = 0 := (h.interior_z k hk).symm.trans hzk
    have hzjet := o.dz_at_zero hk hzk'
    rw [← (h.z_agrees hk).deriv_eq] at hzjet
    have hy : 0 < g.value yH k := by
      rw [Equations.value_yH]
      exact sub_pos.mpr (barrier_at_crossing (o.b_pos k hk) (x_pos o hk).le hsmall hdz hzjet)
    have hyd : 0 < deriv (g.value yH) k := by
      rw [o.derivative_yH hk,o.dD hk,hzk',mul_zero,zero_add]
      exact mul_pos (by linarith [h.upper_x k hk]) (h.increasing_x o hk)
    refine ⟨hy.le,?_⟩
    unfold wronskian
    rw [(o.potential k hk).deriv]
    exact sub_nonpos.mpr ((mul_neg_of_neg_of_pos (m.left k hk.le hkf)
      (mul_pos (o.w_pos k hk) hyd)).le.trans
      (mul_pos hy (mul_pos (o.w_pos k hk) (h.increasing_potential k hk))).le)

/-- Lemma st:potential. -/
theorem ordered_potentials {s : ℝ} (hs : 0 < s) (hD : barrier (g.value x s) < g.value D s) :
    g.value V s < g.value U s := by
  have hgap := potentialGap_pos (z := g.value z s) (x_pos o hs) (h.upper_x s hs)
    (h.shape s hs).1.le (h.shape s hs).2 hD
  rw [← o.potential_difference hs] at hgap
  exact sub_pos.mp (pos_of_mul_pos_right hgap (by linarith [h.first_barrier o hs]))

end BoundaryData
end TwoRadius.Orbit
