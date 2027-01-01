import TwoRadius.DriftCentre
import TwoRadius.BoltComparison
import TwoRadius.BoltJets

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

private theorem linear_weighted_limit {g : Profile} (h : EndControl g) (j : Formula) :
    Tendsto (fun s => s*(g.w s*g.value j s)) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := h.growth j
  apply squeeze_zero_norm' _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1))
  filter_upwards [hn,h.decay,eventually_ge_atTop (0:ℝ)] with s hj hw hs
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hs,pow_succ]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hw hj (abs_nonneg _) (Real.exp_pos _).le) hs
  linarith only [hh]

private theorem weighted_speed {g : Profile} (o : Equations g) {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun t => g.w t*g.F t) (-(g.w s*g.e s)) s := by
  convert (o.weight s hs).mul (o.trace s hs) using 1; ring

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} {r v : ℝ}
    (b : SmoothBolt g B C n) (o : Equations g) (ac : ConicalSlopes g r v) (bounds : EndControl g)
include b o ac bounds

theorem potential_nonnegative {t : ℝ} (ht : 0<t) : 0≤g.F t := by
  obtain ⟨m,_,_,left,right⟩ := b.drift_centre o ac bounds
  let K := fun s => g.P s+(s-m)*(deriv g.P s-1)
  let W := fun s => (s-m)*(g.w s*deriv g.F s)-g.w s*g.F s
  have dWF {s : ℝ} (hs : 0<s) : HasDerivAt (fun j => g.w j*deriv g.F j)
      (g.w s*(deriv g.P s-1)*g.F s) s := by
    have hd : (fun j => g.w j*deriv g.F j) =ᶠ[𝓝 s] g.value (w*F.dot) := by
      filter_upwards [lt_mem_nhds hs] with j hj
      rw [(o.trace j hj).deriv]; rfl
    apply HasDerivAt.congr_of_eventuallyEq _ hd
    convert o.hasDerivAt (w*F.dot) hs using 1
    rw [(o.radial s hs).deriv]; orbit_simp; ring
  have dW (s : ℝ) (hs : 0<s) : deriv W s=g.w s*K s*g.F s := by
    have hh := (((hasDerivAt_id s).sub_const m).mul (dWF hs)).sub (weighted_speed o hs)
    change deriv W s = _
    rw [show deriv W s = _ from hh.deriv]
    rw [(o.trace s hs).deriv]; unfold K; simp only [id_eq]; ring
  have hlim : Tendsto W atTop (𝓝 0) := by
    have h₁ := linear_weighted_limit bounds F.dot
    have h₂ := (tendsto_const_nhds (x := m)).mul (bounds.weighted_limit F.dot)
    have h₃ := (h₁.sub h₂).sub (bounds.weighted_limit F)
    simp only [mul_zero,sub_zero] at h₃
    apply h₃.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    unfold W; rw [(o.trace s hs).deriv]
    change s*(g.w s*(g.P s*g.F s-g.e s))-m*(g.w s*(g.P s*g.F s-g.e s))-g.w s*g.F s = _
    ring
  apply bolt_nodal_comparison o.w_pos b.w_zero b.smooth_F.continuous b.potential_zero
    (fun j hj => (o.trace j hj).differentiableAt) (ac.speed_escape.eventually_gt_atTop 0) W
    (fun _ => rfl) _ hlim dW _ _ ht
  · exact (((continuous_id.sub continuous_const).mul (b.w_cont.mul (b.smooth_F.continuous_deriv (by simp)))).sub
      (b.w_cont.mul b.smooth_F.continuous)).continuousOn
  · intro s hs hsm
    unfold K
    nlinarith only [left s hs hsm, mul_neg_of_neg_of_pos (sub_neg.mpr hsm)
      (sub_pos.mpr (b.drift_slope o ac bounds hs))]
  · intro s hms hs
    unfold K
    nlinarith only [right s hms, mul_pos (sub_pos.mpr hms) (sub_pos.mpr (b.drift_slope o ac bounds hs))]

/-- The potential is strictly increasing and begins below its weighted mean. -/
theorem potential_signs : g.e 0<0 ∧ ∀ s, 0<s → 0<g.F s := by
  have non := fun t ht => b.potential_nonnegative o ac bounds (t := t) ht
  have mono : MonotoneOn g.e (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) b.e_smooth.continuous.continuousOn
    · exact (b.e_smooth.differentiable (by simp)).differentiableOn
    · rw [interior_Ici]; intro j hj; rw [(o.potential j hj).deriv]; exact non j hj
  have bad {s : ℝ} (hs : 0≤s) (he : 0≤g.e s) (hz : g.w s*g.F s=0) : False := by
    have dec : AntitoneOn (fun t => g.w t*g.F t) (Ici s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) (b.w_cont.mul b.smooth_F.continuous).continuousOn
      · rw [interior_Ici]; exact fun j hj => (weighted_speed o (hs.trans_lt hj)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro j hj
        change deriv (fun t => g.w t*g.F t) j ≤ 0
        rw [(weighted_speed o (hs.trans_lt hj)).deriv,neg_nonpos]
        exact mul_nonneg (o.w_pos j (hs.trans_lt hj)).le (he.trans (mono hs (hs.trans (le_of_lt hj)) (le_of_lt hj)))
    obtain ⟨j,hj,hF⟩ := ((eventually_gt_atTop s).and (ac.speed_escape.eventually_gt_atTop 0)).exists
    have hh : g.w j*g.F j ≤ g.w s*g.F s := dec (le_refl s) hj.le hj.le
    rw [hz] at hh
    exact (mul_pos (o.w_pos j (hs.trans_lt hj)) hF).not_ge hh
  refine ⟨lt_of_not_ge (fun he => bad le_rfl he (by rw [b.w_zero,zero_mul])),?_⟩
  intro s hs
  apply lt_of_le_of_ne (non s hs)
  intro hzero
  have hm : IsLocalMin g.F s := by
    filter_upwards [lt_mem_nhds hs] with j hj
    exact hzero ▸ non j hj
  have heq := (o.trace s hs).deriv
  rw [hm.deriv_eq_zero,← hzero,mul_zero,zero_sub] at heq
  exact bad hs.le (by linarith) (by rw [← hzero,mul_zero])

omit ac bounds in
theorem potential_jet : 2*deriv g.F 0 = -g.e 0 := by
  let H := fun t => g.F t-2*(deriv g.a t/g.a t)
  let L := fun t => g.b t*deriv g.F t
  let R := fun t => H t*g.b t*g.F t-deriv g.b t*g.F t-g.b t*g.e t
  have hF := b.smooth_F
  have hdF := (contDiff_infty_iff_deriv.mp hF).2
  have hb := b.smooth_b
  have hdb := (contDiff_infty_iff_deriv.mp hb).2
  have ha := b.a_smooth
  have hda := (contDiff_infty_iff_deriv.mp ha).2
  have he := b.e_smooth
  have na : ∀ t, g.a t≠0 := fun t => (b.a_positive t).ne'
  have hH : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have hL : ContDiff ℝ ∞ L := hb.mul hdF
  have hR : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have hh := deriv_eq_at_bolt hL hR (fun t ht => by
    unfold L R H
    rw [(o.trace t ht).deriv,o.drift t ht,o.radius_derivative ht,(o.radius_b t ht).deriv]
    field_simp [na t])
  have d {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) := (h.differentiable (by simp) 0).hasDerivAt
  rw [show deriv L 0 = _ from ((d hb).mul (d hdF)).deriv,
    show deriv R 0 = _ from (((((d hH).mul (d hb)).mul (d hF)).sub ((d hdb).mul (d hF))).sub ((d hb).mul (d he))).deriv] at hh
  simp [b.b_zero,b.b'_zero,b.potential_zero] at hh
  apply (mul_left_cancel₀ b.n_pos.ne')
  nlinarith only [hh]

end SmoothBolt
end TwoRadius.Orbit
