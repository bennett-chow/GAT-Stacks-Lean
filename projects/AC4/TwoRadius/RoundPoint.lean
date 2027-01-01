import TwoRadius.RoundPinching

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

private theorem round_end_fluxes {a f r : ℝ → ℝ} {A : ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (ea : AxisEnd a A) (ray : CanonicalRay r f)
    (pos : ∀ t, 0<t → 0<a t) (sol : ∀ t, 0<t → SolitonOnRay a a a f t) :
    let k := radialK f
    let l := angularK f
    let w := orbitWeight a a a f
    Tendsto (scalarFlux k (deriv f) w) atTop (𝓝 0) ∧
    Tendsto (pinchingFlux k l (deriv f) (logRate a) w) atTop (𝓝 0) := by
  let k := radialK f
  let l := angularK f
  let w := orbitWeight a a a f
  have pot := ray.potential_limits sf
  have ef := pot.2.add ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_div_atTop (2:ℝ))
  rw [add_zero] at ef
  have eF : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)) := ef.congr fun t => by ring
  have wF : Tendsto (fun t => w t*deriv f t) atTop (𝓝 0) := by
    have lim := ((ea.length.pow 3).mul pot.1).mul (conical_exp_decay eF 4)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [w,orbitWeight]; field_simp [ht.ne']
  have wz : Tendsto (fun t => w t*logRate a t) atTop (𝓝 0) := by
    simpa using (weight_zero ea ea ea eF).mul ea.rate_zero
  have aInf := tendsto_id.num ea.pos ea.length
  have el : Tendsto l atTop (𝓝 0) := by
    apply (((tendsto_const_nhds (x := (1:ℝ))).sub (ea.rate.pow 2)).div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp aInf)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (round_curvature_values sa (pos t ht) (sol t ht)).2.1.symm
  have zF : Tendsto (fun t => logRate a t*deriv f t) atTop (𝓝 (1/2)) := by
    have lim := (ea.rate.div ea.length ea.pos.ne').mul pot.1
    rw [div_self ea.pos.ne',one_mul] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [logRate]; field_simp [(pos t ht).ne',ht.ne']
  have ek : Tendsto k atTop (𝓝 0) := by
    have lim := ((tendsto_const_nhds (x := (1:ℝ)/2)).sub zF).sub (el.const_mul 2)
    norm_num at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [k,l]; linarith only [(round_curvature_values sa (pos t ht) (sol t ht)).2.2]
  constructor
  · have lim := wF.mul ek
    rw [mul_zero] at lim
    exact lim.congr fun t => by change _=w t*(deriv f t*k t); ring
  · have lim := ((((wF.mul ek).mul el).const_mul 2)).sub
      (((wz.mul (ek.sub el)).mul (ek.add el)).const_mul 4)
    norm_num at lim
    exact lim.congr fun t => by change _=w t*(2*deriv f t*k t*l t-4*logRate a t*(k t-l t)*(k t+l t)); ring

/-- On a round interval containing the whole positive ray, the two inward
boundary conditions select the Euclidean slope. The AC end supplies the
outward limits of both curvature fluxes. -/
theorem unit_slope_of_round_fluxes {I : Set ℝ} (op : IsOpen I) (convex : Convex ℝ I)
    (cover : Ioi 0 ⊆ I) {a f r : ℝ → ℝ} {A : ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (ea : AxisEnd a A) (ray : CanonicalRay r f)
    (pos : ∀ t∈I, 0<a t) (sol : ∀ t∈I, SolitonOnRay a a a f t)
    (leftS : SmallLeft I (scalarFlux (radialK f) (deriv f) (orbitWeight a a a f)))
    (leftP : SmallLeft I (pinchingFlux (radialK f) (angularK f) (deriv f) (logRate a) (orbitWeight a a a f))) :
    A=1 := by
  let w := orbitWeight a a a f
  let F := deriv f
  let z := logRate a
  let k := radialK f
  let l := angularK f
  have rates {t : ℝ} (ht : t∈I) : RoundCurvatureRates k l F z w t :=
    round_curvature_rates sa sf (Filter.eventually_of_mem (op.mem_nhds ht) (fun j h => ⟨pos j h,sol j h⟩))
  have pw (t : ℝ) (ht : t∈I) : 0<w t := mul_pos (mul_pos (mul_pos (pos t ht) (pos t ht)) (pos t ht)) (Real.exp_pos _)
  obtain ⟨hJ,hP⟩ := round_end_fluxes sa sf ea ray (fun _ h => pos _ (cover h)) (fun _ h => sol _ (cover h))
  have tailI := (eventually_gt_atTop (0:ℝ)).mono fun _ ht => cover ht
  have sc := round_scalar_nonnegative op convex tailI (fun _ h => rates h) pw leftS hJ
  have eq := round_pinching op convex tailI (fun _ h => rates h) pw sc leftP hP
  have xPos := ea.rate.eventually (lt_mem_nhds ea.pos)
  have tail : k =ᶠ[atTop] l := by
    filter_upwards [eventually_gt_atTop (0:ℝ),xPos] with t ht hx using eq t (cover ht) (div_pos hx (pos t (cover ht))).ne'
  obtain ⟨T,hT⟩ := eventually_atTop.mp tail
  have Fbig := (tendsto_id.num (show (0:ℝ)<1/2 by norm_num) (ray.potential_limits sf).1).eventually_gt_atTop 0
  have speed : deriv a =ᶠ[atTop] fun _ => 1 := by
    filter_upwards [eventually_gt_atTop T,eventually_gt_atTop (0:ℝ),xPos,Fbig] with t tt ht hx hf
    have germ : k =ᶠ[𝓝 t] l := (lt_mem_nhds tt).mono fun _ h => hT _ h.le
    have d := germ.deriv_eq
    rw [(rates (cover ht)).radial.deriv,(rates (cover ht)).angular.deriv,← germ.eq_of_nhds] at d
    simp only [sub_self,mul_zero,sub_zero] at d
    have lk0 : l t=0 := germ.eq_of_nhds ▸ (mul_eq_zero.mp d).resolve_left hf.ne'
    have val := (round_curvature_values sa (pos t (cover ht)) (sol t (cover ht))).2.1
    change l t=_ at val
    rw [lk0] at val
    have num := (div_eq_zero_iff.mp val.symm).resolve_right (pow_ne_zero _ (pos t (cover ht)).ne')
    nlinarith only [num,hx]
  exact tendsto_nhds_unique_of_eventuallyEq ea.rate tendsto_const_nhds speed

/-- A regular round principal ray whose radius vanishes at finite arclength
has unit cone slope and is the Gaussian arclength profile. The vanishing
orbit weight at the endpoint supplies the inward curvature flux limits. -/
theorem gaussian_profile_from_point {a f r : ℝ → ℝ} {A : ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (ea : AxisEnd a A) (ray : CanonicalRay r f)
    (pos : ∀ t, 0<t → 0<a t) (sol : ∀ t, 0<t → SolitonOnRay a a a f t) (origin : a 0=0) :
    A=1 ∧ ∀ t, 0<t → a t=t ∧ f t=t^2/4 := by
  let w := orbitWeight a a a f
  let F := deriv f
  let z := logRate a
  let k := radialK f
  let l := angularK f
  let S := scalarSixth f
  have w0 : w 0=0 := by simp [w,orbitWeight,origin]
  have cF := (contDiff_infty_iff_deriv.mp sf).2
  have ck : Continuous k := (continuous_const.sub (cF.continuous_deriv (by simp))).div_const 3
  have cS : Continuous S := (sf.continuous.sub (cF.continuous.pow 2)).div_const 6
  have cl : Continuous l := cS.sub ck
  have cw : Continuous w := ((sa.continuous.mul sa.continuous).mul sa.continuous).mul (Real.continuous_exp.comp sf.continuous.neg)
  have wz0 : Tendsto (fun t => w t*z t) (𝓝[>] 0) (𝓝 0) := by
    have cc := ((sa.continuous.pow 2).mul (sa.continuous_deriv (by simp))).mul (Real.continuous_exp.comp sf.continuous.neg)
    have h := cc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hh : Tendsto (fun t => a t^2*deriv a t*Real.exp (-f t)) (𝓝[>] 0) (𝓝 0) := by simpa [origin,Pi.mul_def,Pi.pow_def,Pi.neg_def,Function.comp_def] using h
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    dsimp [w,z,logRate,orbitWeight]; field_simp [(pos t ht).ne']
  have left : Tendsto (pinchingFlux k l F z w) (𝓝[>] 0) (𝓝 0) := by
    have lf := cF.continuous.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have lk := ck.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have ll := cl.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have lw := cw.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have lim := ((((lw.mul lf).mul lk).mul ll).const_mul 2).sub
      (((wz0.mul (lk.sub ll)).mul (lk.add ll)).const_mul 4)
    simp only [w0,zero_mul,mul_zero,sub_zero] at lim
    exact lim.congr fun t => by dsimp [pinchingFlux]; ring
  have leftS : Tendsto (scalarFlux k F w) (𝓝[>] 0) (𝓝 0) := by
    have ch : Continuous (scalarFlux k F w) := cw.mul (cF.continuous.mul ck)
    have h := ch.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [scalarFlux,w0] using h
  have one := unit_slope_of_round_fluxes isOpen_Ioi (convex_Ioi _) (Subset.rfl (s := Ioi 0)) sa sf ea ray
    pos sol (smallLeft_of_right_limit leftS) (smallLeft_of_right_limit left)
  subst A
  refine ⟨rfl,fun t ht => ?_⟩
  obtain ⟨_,ha,hf⟩ := gaussian_profile_of_unit_slope sa sf ea ray pos sol t ht
  rw [origin,add_zero] at ha
  exact ⟨ha,by simpa only [ha] using hf⟩

end TwoRadius.Orbit
