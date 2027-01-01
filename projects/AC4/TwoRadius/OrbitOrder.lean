import TwoRadius.BoltCalculus
import TwoRadius.SmoothBolt

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

namespace Equations
variable {g : Profile} (o : Equations g) {s : ℝ} (hs : 0<s)
include o hs
theorem ratio_rate : deriv (g.value Q) s = g.value Q s*(g.β s-g.α s) := by
  rw [(o.hasDerivAt Q hs).deriv]; orbit_simp; ring
theorem ratio_second : deriv (deriv (g.value Q)) s =
    (g.P s+g.β s-g.α s)*deriv (g.value Q) s + 4*g.value Q s*(g.value x s-1)/g.value D s := by
  rw [(o.eventually_deriv hs Q).deriv_eq,(o.hasDerivAt Q.dot hs).deriv,o.ratio_rate hs]
  orbit_simp
  field_simp [(o.a_pos s hs).ne']; ring
theorem diff_flux : HasDerivAt (g.value (w*(β-α))) (4*g.w s*(g.value x s-1)/g.value D s) s := by
  convert o.hasDerivAt (w*(β-α)) hs using 1
  orbit_simp; field_simp [(o.a_pos s hs).ne']; ring
end Equations

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} {r v : ℝ} (b : SmoothBolt g B C n)
  (o : Equations g) (ac : ConicalSlopes g r v) (bounds : EndControl g)
include b o ac

theorem ratio_le_one {s : ℝ} (hs : 0≤s) : g.value Q s ≤ 1 := by
  let y := fun t => 1-g.value Q t
  have d (t) : HasDerivAt y (-deriv (g.value Q) t) t := ((b.smooth_Q.differentiable (by simp) t).hasDerivAt.const_sub 1)
  have hy : Continuous y := continuous_const.sub b.smooth_Q.continuous
  have ht : ∀ᶠ t in atTop, 0 < y t := (ac.ratio_limit.eventually (gt_mem_nhds ac.short_axis)).mono
    (fun _ h => sub_pos.mpr h)
  have h0 := lower_from_bolt hy ht (fun t ht hn hm => by
    have dy := hm.deriv_eq_zero
    have dq : deriv (g.value Q) t = 0 := by rw [(d t).deriv] at dy; linarith
    have hp : 0 < g.value Q t := by rw [value_Q]; exact div_pos (o.b_pos t ht) (o.a_pos t ht)
    have hq1 : 1 < g.value Q t := by change 1-g.value Q t < 0 at hn; linarith
    have hx : 0 < g.value x t-1 := by change 0 < g.value Q t*g.value Q t-1; nlinarith
    have hD : 0 < g.value D t := by rw [Equations.value_D]; exact sq_pos_of_pos (b.a_positive t)
    have hdd : deriv (deriv y) t < 0 := by
      rw [show deriv y = fun j => -deriv (g.value Q) j from funext fun j => (d j).deriv,
        deriv.fun_neg,o.ratio_second ht,dq,mul_zero,zero_add]
      exact neg_lt_zero.mpr (div_pos (mul_pos (by linarith) hx) hD)
    have drop := right_drop (hy.continuousAt) dy hdd
    obtain ⟨j,hj,hlt⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and drop).exists
    exact hlt.not_ge hj) hs
  change min 0 (1-g.value Q 0) ≤ 1-g.value Q s at h0
  rw [b.Q_zero] at h0; linarith [show min 0 (1-(0:ℝ)) = 0 by norm_num]

include bounds
theorem axis_order {s : ℝ} (hs : 0 < s) : g.value x s < 1 ∧ 0 < g.value u s := by
  let J := g.value (w*(β-α))
  have hQ {t : ℝ} (ht : 0<t) : 0 < g.value Q t := by rw [value_Q]; exact div_pos (o.b_pos t ht) (o.a_pos t ht)
  have hx {t : ℝ} (ht : 0<t) : g.value x t ≤ 1 := by
    change g.value Q t*g.value Q t ≤ 1
    nlinarith [mul_nonneg (hQ ht).le (sub_nonneg.mpr (b.ratio_le_one o ac ht.le)), b.ratio_le_one o ac ht.le]
  have hD {t : ℝ} (ht : 0<t) : 0 < g.value D t := by rw [Equations.value_D]; exact sq_pos_of_pos (o.a_pos t ht)
  have endJ : Tendsto J atTop (𝓝 0) := bounds.weighted_limit (β-α)
  have anti : AntitoneOn J (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht => (o.diff_flux ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun t ht => (o.diff_flux ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro t ht
      rw [(o.diff_flux ht).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by linarith [o.w_pos t ht]) (sub_nonpos.mpr (hx ht))) (hD ht).le
  have hJ {t : ℝ} (ht : 0<t) : 0 ≤ J t := by
    apply le_of_tendsto endJ
    filter_upwards [eventually_ge_atTop t] with j hj using anti ht (ht.trans_le hj) hj
  have mono : MonotoneOn (g.value Q) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) b.smooth_Q.continuous.continuousOn
    · rw [interior_Ioi]; exact b.smooth_Q.differentiable (by simp) |>.differentiableOn
    · rw [interior_Ioi]; intro t ht
      rw [o.ratio_rate ht]
      exact mul_nonneg (hQ ht).le (nonneg_of_mul_nonneg_right (hJ ht) (o.w_pos t ht))
  have hstrict {t : ℝ} (ht : 0<t) : g.value x t < 1 := by
    have hh : g.value Q t ≤ r := by
      apply ge_of_tendsto ac.ratio_limit
      filter_upwards [eventually_ge_atTop t] with j hj using mono ht (ht.trans_le hj) hj
    change g.value Q t*g.value Q t < 1
    nlinarith [mul_pos (hQ ht) (sub_pos.mpr (hh.trans_lt ac.short_axis)),hh.trans_lt ac.short_axis]
  have Jpos := positive_of_decreasing_to_zero (F := J) (fun t ht => by
    rw [(o.diff_flux ht).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [o.w_pos t ht])
      (sub_neg.mpr (hstrict ht))) (hD ht)) endJ hs
  exact ⟨hstrict hs,mul_pos (o.b_pos s hs) (pos_of_mul_pos_right Jpos (o.w_pos s hs).le)⟩

end SmoothBolt
end TwoRadius.Orbit
