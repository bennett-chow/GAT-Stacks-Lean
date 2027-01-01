import TwoRadius.KahlerOrbit

open Filter Topology Set
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

namespace FIK
/-- Squared Hopf radius of the normalized shrinking FIK solution in the
moment coordinate t=(a²-4)/2. -/
noncomputable def Y (t : ℝ) := t*(Real.sqrt 2*t+4)/(t+2)
end FIK

private noncomputable def productRadius (g : Profile) (s : ℝ) := g.a s^2*g.b s^2
private noncomputable def residue (g : Profile) (U s : ℝ) :=
  U^3*productRadius g s-(2*(U*g.moment s)^2+4*(U*g.moment s)+4-8*U^2)

private theorem residue_rate {g : Profile} (o : Equations g) {U : ℝ}
    (k : ∀ s, 0<s → g.a s*deriv g.a s=g.b s) (speed : ∀ s, 0≤s → g.F s=U*g.b s)
    {s : ℝ} (hs : 0<s) :
    HasDerivAt (residue g U) (g.b s*U*residue g U s) s := by
  have ha := (o.radius_a s hs).differentiableAt.hasDerivAt
  have hb := (o.radius_b s hs).differentiableAt.hasDerivAt
  have dg : HasDerivAt (productRadius g) (g.b s*(U*productRadius g s+8-2*(g.moment s)^2)) s := by
    convert (ha.pow 2).mul (hb.pow 2) using 1 <;> try rfl
    have vr := o.vertical_rate k hs
    rw [speed s hs.le] at vr
    field_simp [(o.a_pos s hs).ne'] at vr
    unfold productRadius Profile.moment
    have hh := k s hs
    simp only [Pi.pow_apply]
    linear_combination (norm := ring_nf) -(g.b s)/2*vr - 2*(g.b s)^2*hh
  have dt := (o.moment_rate k hs).const_mul U
  convert (dg.const_mul (U^3)).sub (((((dt.pow 2).const_mul 2).add (dt.const_mul 4)).add_const 4).sub_const (8*U^2)) using 1 <;> try rfl
  unfold residue; ring

namespace SignedBolt
variable {g : Profile} {A B : ℝ} (bolt : SignedBolt g 1) (o : Equations g) (ac : ConicalEnd g A B)
    (k : ∀ s, 0<s → g.a s*deriv g.a s=g.b s) (a0 : g.a 0^2=4)
include bolt o ac k a0

/-- The disappearing integration constant selects the FIK slope. The decay
calculation uses the original radial weight, so it requires no boundary
condition for the first-order equation beyond the differentiated AC end. -/
theorem explicit_profile :
    (∀ s, 0≤s → g.b s^2=FIK.Y (g.moment s)) ∧
    (∀ s, 0≤s → g.e s=(g.moment s-2)/Real.sqrt 2) ∧
    (∀ s, 0≤s → g.F s=g.b s/Real.sqrt 2) := by
  obtain ⟨_,_,b⟩ := bolt.factors o
  obtain ⟨U,hU⟩ := bolt.speed_multiple o k
  have bounds := ac.controls bolt o
  have u_pos : 0<U := by
    have hh := (b.potential_signs o ac.slopes bounds).2 1 zero_lt_one
    rw [hU 1 zero_le_one] at hh
    exact pos_of_mul_pos_left hh (o.b_pos 1 zero_lt_one).le
  have hmt : Continuous g.moment := by unfold Profile.moment; have := bolt.a_smooth.continuous; fun_prop
  have t0 : g.moment 0=0 := by simp [Profile.moment,a0]
  have pot (s : ℝ) (hs : 0≤s) : g.e s=g.e 0+U*g.moment s := by
    have hz := constant_on_segment (f := fun j => g.e j-U*g.moment j) hs
      (bolt.e_smooth.continuous.sub (continuous_const.mul hmt)).continuousOn (fun j hj => by
        convert (o.potential j hj.1).sub ((o.moment_rate k hj.1).const_mul U) using 1
        rw [hU j hj.1.le]; ring)
    rw [t0] at hz; linarith only [hz]
  let H := fun s => Real.exp (-(U*g.moment s))*residue g U s
  have hc : Continuous H := by
    have := bolt.a_smooth.continuous
    have := bolt.b_smooth.continuous
    unfold H residue productRadius
    fun_prop
  have same (s : ℝ) (hs : 0≤s) : H s=H 0 := by
    apply constant_on_segment hs hc.continuousOn
    intro j hj
    convert (((o.moment_rate k hj.1).const_mul U).neg.exp.mul (residue_rate o k hU hj.1)) using 1
    ring
  obtain ⟨m,hm,mw⟩ := bolt.radial_weight
  let tF := (D-4)*const (1/2)
  let vF := const U*tF
  let j := (const (U^3)*D*Formula.sq Formula.b -
    (2*Formula.sq vF+4*vF+4-const (8*U^2))) * Formula.sq ia*ib
  have limit : Tendsto H atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := Real.exp (g.e 0)/m)).mul (bounds.weighted_limit j)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [mw,pot s hs.le,neg_add,Real.exp_add,Real.exp_neg (g.e 0)]
    unfold H residue productRadius Profile.moment j vF tF
    orbit_simp
    field_simp [hm.ne',(Real.exp_pos _).ne',(o.a_pos s hs).ne',(o.b_pos s hs).ne']
  have atBolt : H 0=0 := tendsto_nhds_unique (tendsto_const_nhds (x := H 0))
    (limit.congr' (by filter_upwards [eventually_ge_atTop (0:ℝ)] with j hj using same j hj))
  have hu : U^2=1/2 := by
    simp [H,residue,productRadius,b.b_zero,t0] at atBolt
    linarith only [atBolt]
  have hsq := Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have hsqp := Real.sqrt_pos.mpr (show 0<(2:ℝ) by norm_num)
  have us : U*Real.sqrt 2=1 := by
    have eqn : (U*Real.sqrt 2)^2=1 := by rw [mul_pow,hu,hsq]; norm_num
    nlinarith only [eqn,mul_pos u_pos hsqp,sq_nonneg (U*Real.sqrt 2-1)]
  have F' : deriv g.F 0=U := by
    have he := deriv_eq_at_bolt b.smooth_F (contDiff_const.mul bolt.b_smooth : ContDiff ℝ ∞ (fun s => U*g.b s))
      (fun j hj => hU j hj.le)
    rw [((bolt.b_smooth.differentiable (by simp) 0).hasDerivAt.const_mul U).deriv,bolt.collapse_rate] at he
    simpa using he
  have trace := b.potential_jet o
  rw [F'] at trace
  refine ⟨?_,?_,?_⟩
  · intro s hs
    have hres : residue g U s=0 := (mul_eq_zero.mp ((same s hs).trans atBolt)).resolve_left (Real.exp_pos _).ne'
    have hD : g.a s^2=4+2*g.moment s := by unfold Profile.moment; ring
    have hden : g.moment s+2≠0 := by nlinarith [sq_pos_of_pos (b.a_positive s)]
    unfold residue productRadius at hres
    rw [hD] at hres
    unfold FIK.Y
    apply (eq_div_iff hden).mpr
    rw [show U^3=U/2 by rw [pow_succ,hu]; ring,mul_pow,hu] at hres
    linear_combination (norm := ring_nf) Real.sqrt 2*hres + (4*g.moment s-g.b s^2*(g.moment s+2))*us
  · intro s hs
    rw [pot s hs]
    apply (eq_div_iff hsqp.ne').mpr
    linear_combination (norm := ring_nf) (g.moment s-2)*us + Real.sqrt 2*trace
  · intro s hs
    rw [hU s hs]; apply (eq_div_iff hsqp.ne').mpr
    linear_combination g.b s*us

end SignedBolt
end TwoRadius.Orbit
