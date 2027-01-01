import TwoRadius.EqualAxes
import TwoRadius.ConeRay

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- The two independent round-orbit soliton equations in arclength.
Here x=a' and F=f'; these are the equations preceding (3 in all) in
Chow, Ricci Solitons in Low Dimensions, Chapter 6 (GSM 235). -/
theorem round_soliton_rates {a f : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (pa : 0<a s) (sol : SolitonOnRay a a a f s) :
    deriv (deriv a) s=deriv f s*deriv a s + 2*(1-(deriv a s)^2)/a s-a s/2 ∧
    deriv (deriv f) s=3*deriv (deriv a) s/a s+1/2 := by
  have dx := (contDiff_infty_iff_deriv.mp sa).2.differentiable (by simp) s
  have dlog := (dx.hasDerivAt.div (sa.differentiable (by simp) s).hasDerivAt pa.ne').deriv
  change deriv (logRate a) s=(deriv (deriv a) s*a s-deriv a s*deriv a s)/a s^2 at dlog
  have tan := sol.tensor .i .i
  have rad := sol.tensor .r .r
  rw [Frame.first_ricci,(Frame.hess_diag ..).2.1,ite_eq_left rfl] at tan
  rw [Frame.radial_ricci,(Frame.hess_diag ..).1,ite_eq_left rfl] at rad
  dsimp only [orbitRates,radialJet,Frame.intrinsic] at tan rad
  rw [dlog] at tan rad
  unfold logRate at tan rad
  constructor
  · field_simp [pa.ne'] at tan ⊢
    linear_combination (norm := ring_nf) -tan
  · field_simp [pa.ne'] at rad ⊢
    apply mul_left_cancel₀ pa.ne'
    linear_combination (norm := ring_nf) rad

/-- In a round chart the speed x=a' satisfies a scalar ratio-flux equation.
The coupling is regular at x=1, the flat solution. -/
theorem speed_flux_rate {a f : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f)
    (sol : ∀ᶠ t in 𝓝 s, 0<a t ∧ SolitonOnRay a a a f t) :
    let x := deriv a
    let w := fun t => a t*Real.exp (-f t)
    HasDerivAt (fun t => w t*deriv x t)
      (w s*(2*x s*(x s+1)/a s^2)*(x s-1)) s := by
  dsimp only
  let x := deriv a
  let F := deriv f
  have dx := (contDiff_infty_iff_deriv.mp sa).2.differentiable (by simp) s
  have dF := (contDiff_infty_iff_deriv.mp sf).2.differentiable (by simp) s
  have da := (sa.differentiable (by simp) s).hasDerivAt
  have df := (sf.differentiable (by simp) s).hasDerivAt
  have hs := sol.self_of_nhds
  have eq : deriv x =ᶠ[𝓝 s] fun t => F t*x t + 2*(1-(x t)^2)/a t-a t/2 :=
    sol.mono fun t ht => (round_soliton_rates sa ht.1 ht.2).1
  have ddx := (((dF.hasDerivAt.mul dx.hasDerivAt).add
    ((((hasDerivAt_const s (1:ℝ)).sub (dx.hasDerivAt.pow 2)).const_mul 2).div da hs.1.ne')).sub (da.div_const 2))
  have rhs : HasDerivAt (deriv x) _ s := ddx.congr_of_eventuallyEq eq
  have dw := da.mul df.neg.exp
  have rad := (round_soliton_rates sa hs.1 hs.2).2
  convert dw.mul rhs using 1
  dsimp [x,F,id_def]
  rw [rad]
  field_simp [hs.1.ne']; ring

/-- The unit cone slope selects the Gaussian curve on a round principal ray.
No singular-orbit data are needed. The potential is in the normalization
R+|grad f|²=f. -/
theorem gaussian_profile_of_unit_slope {a f r : ℝ → ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (endA : AxisEnd a 1)
    (ray : CanonicalRay r f) (pos : ∀ t, 0<t → 0<a t) (sol : ∀ t, 0<t → SolitonOnRay a a a f t) :
    ∀ t, 0<t → deriv a t=1 ∧ a t=t+a 0 ∧ f t=(a t)^2/4 := by
  let x := deriv a
  let w := fun t => a t*Real.exp (-f t)
  let J := fun t => w t*deriv x t
  let u := fun t => x t-1
  let V := fun t => 2*x t*(x t+1)/(a t)^2
  have pw {t : ℝ} (ht : 0<t) : 0<w t := mul_pos (pos t ht) (Real.exp_pos _)
  have dW {t : ℝ} (ht : 0<t) : HasDerivAt w (w t*(logRate a t-deriv f t)) t := by
    convert ((sa.differentiable (by simp) t).hasDerivAt.mul (sf.differentiable (by simp) t).hasDerivAt.neg.exp) using 1
    dsimp [w,logRate]; field_simp [(pos t ht).ne']; ring
  have dx := (contDiff_infty_iff_deriv.mp sa).2.differentiable (by simp)
  have pot := ray.potential_limits sf
  have ef := pot.2.add ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_div_atTop (2:ℝ))
  rw [add_zero] at ef
  have eF : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)) := ef.congr fun t => by ring
  have aInf := tendsto_id.num endA.pos endA.length
  have weight := weight_zero endA endA endA eF
  have hw2 : Tendsto (fun t => w t*a t) atTop (𝓝 0) := by
    apply (weight.div_atTop aInf).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [orbitWeight,w]; field_simp [(pos t ht).ne']
  have hw : Tendsto w atTop (𝓝 0) := by
    apply (hw2.div_atTop aInf).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using mul_div_cancel_right₀ _ (pos t ht).ne'
  have xRate : Tendsto (fun t => deriv x t/a t) atTop (𝓝 0) := by
    have one := (pot.1.mul endA.rate).div endA.length one_ne_zero
    have two := ((((tendsto_const_nhds (x := (1:ℝ))).sub (endA.rate.pow 2)).const_mul 2).div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp aInf))
    have lim := (one.add two).sub_const (1/2)
    norm_num at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change _ = deriv (deriv a) t/a t
    rw [(round_soliton_rates sa (pos t ht) (sol t ht)).1]
    field_simp [(pos t ht).ne',ht.ne']
  have hJ : Tendsto J atTop (𝓝 0) := by
    have lim := hw2.mul xRate
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change w t*a t*(deriv x t/a t)=w t*deriv x t
    field_simp [(pos t ht).ne']
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u,x] using endA.rate.sub_const 1
  have coeff : Tendsto (fun t => V t*t^2) atTop (𝓝 4) := by
    have lim := ((endA.rate.const_mul 2).mul (endA.rate.add_const 1)).div
      (endA.length.pow 2) (by norm_num)
    norm_num at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [V,x]; field_simp [(pos t ht).ne',ht.ne']
  let p := fun t => (w t)⁻¹
  let q := fun t => w t*V t
  have rates {t : ℝ} (ht : 0<t) : HasDerivAt u (p t*J t) t ∧ HasDerivAt J (q t*u t) t := by
    constructor
    · convert ((dx t).hasDerivAt.sub_const 1) using 1
      dsimp [p,J,x]; field_simp [(pw ht).ne']
    · exact speed_flux_rate sa sf ((lt_mem_nhds ht).mono fun z h => ⟨pos z h,sol z h⟩)
  have vanish : ∀ᶠ t in atTop, u t=0 := by
    apply zero_of_decaying_flux (J := J) (w := w) (show 0≤(5:ℝ) by norm_num) zero_le_one hu hJ hw
    have big := (tendsto_id.num (show (0:ℝ)<1/2 by norm_num) pot.1).eventually_ge_atTop 2
    filter_upwards [eventually_gt_atTop (0:ℝ),big,endA.rate_zero.eventually (gt_mem_nhds zero_lt_one),
      coeff.abs.eventually (gt_mem_nhds (by norm_num : |(4:ℝ)|<5))] with t ht F α v
    obtain ⟨du,dJ⟩ := rates ht
    refine ⟨pw ht,du.differentiableAt,dJ.differentiableAt,(dW ht).differentiableAt,?_,?_,?_⟩
    · rw [(dW ht).deriv]
      nlinarith only [mul_nonneg (pw ht).le (show 0≤deriv f t-logRate a t-1 by linarith)]
    · rw [dJ.deriv]; dsimp [q]; rw [abs_mul,abs_mul,abs_of_pos (pw ht)]
      rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at v
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (sq_pos_of_pos ht)).mpr v.le) (pw ht).le) (abs_nonneg _)
    · rw [du.deriv,abs_mul,abs_of_pos (inv_pos.mpr (pw ht)),one_mul,inv_mul_eq_div]
  have flat {t : ℝ} (ht : 0<t) : x t=1 ∧ deriv x t=0 := by
    have reg (z : ℝ) (hz : t≤z) : ContinuousAt p z ∧ ContinuousAt q z := by
      have posZ := ht.trans_le hz
      have cw := (dW posZ).continuousAt
      have cx := (dx z).continuousAt
      exact ⟨cw.inv₀ (pw posZ).ne',cw.mul (((continuousAt_const.mul cx).mul (cx.add continuousAt_const)).div
        (sa.continuous.continuousAt.pow 2) (pow_ne_zero _ (pos z posZ).ne'))⟩
    obtain ⟨h₁,h₂⟩ := zero_pair_of_zero_tail (s := t) reg (fun _ hz => rates (ht.trans_le hz))
      (fun _ hz => inv_ne_zero (pw (ht.trans_le hz)).ne') vanish
    exact ⟨sub_eq_zero.mp h₁,(mul_eq_zero.mp h₂).resolve_left (pw ht).ne'⟩
  intro t ht
  obtain ⟨speed,acc⟩ := flat ht
  obtain ⟨tan,rad⟩ := round_soliton_rates sa (pos t ht) (sol t ht)
  change deriv x t=_ at tan
  change _=3*deriv x t/a t+1/2 at rad
  change deriv x t=deriv f t*x t+2*(1-x t^2)/a t-a t/2 at tan
  rw [acc,speed] at tan
  simp only [one_pow,sub_self,mul_zero,zero_div,add_zero,mul_one] at tan
  rw [acc] at rad
  simp only [mul_zero,zero_div,zero_add] at rad
  have F : deriv f t=a t/2 := by linarith
  have tr := (sol t ht).trace
  dsimp only [orbitRates,logRate] at tr
  change deriv (deriv f) t=(deriv f t-x t/a t-x t/a t-x t/a t)*deriv f t-(f t-2) at tr
  rw [rad,F,speed] at tr
  refine ⟨speed,?_,?_⟩
  · obtain ⟨z,hz,Z⟩ := exists_deriv_eq_slope a ht sa.continuous.continuousOn
      (sa.differentiable (by simp)).differentiableOn
    change x z=_ at Z
    rw [(flat hz.1).1,sub_zero,eq_div_iff ht.ne'] at Z
    linarith only [Z]
  · field_simp [(pos t ht).ne'] at tr ⊢
    nlinarith only [tr]

end TwoRadius.Orbit
