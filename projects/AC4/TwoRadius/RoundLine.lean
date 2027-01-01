import TwoRadius.RoundPoint
import TwoRadius.InwardDrift

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- Convert the drift estimates at selected radii into simultaneous estimates
for both curvature fluxes. Y is the inverse thirty-second root of the weight. -/
private theorem inward_flux_bound {a x k l F z Y C : ℝ} (pa : 0<a) (hy : 1≤Y) (hc : 0<C)
    (recip : a⁻¹ ≤ C*Y^5) (shape : |z|≤Y) (df : |F|≤4*Y)
    (angular : l=(1-x^2)/a^2) (rate : z=x/a) (tan : z*F+k+2*l=1/2) :
    let M := 10+2*(C^2+1)
    |F*k|≤18*M^3*Y^30 ∧ |2*F*k*l-4*z*(k-l)*(k+l)|≤18*M^3*Y^30 := by
  let Q := Y^10
  let B := C^2+1
  let M := 10+2*B
  have y0 : 0<Y := lt_of_lt_of_le zero_lt_one hy
  have q1 : 1≤Q := one_le_pow₀ hy
  have yq : Y≤Q := by simpa [Q] using (pow_le_pow_right₀ hy (by decide : 1≤10))
  have y2 : Y^2≤Q := pow_le_pow_right₀ hy (by decide : 2≤10)
  have b1 : 1≤B := by dsimp [B]; linarith [sq_nonneg C]
  have m1 : 1≤M := by dsimp [M]; linarith
  have L : |l|≤B*Q := by
    have val : l=(a⁻¹)^2-z^2 := by rw [angular,rate]; field_simp [pa.ne']
    have bnd := abs_sub (a⁻¹^2) (z^2)
    have invPow := pow_le_pow_left₀ (inv_nonneg.mpr pa.le) recip 2
    have zPow := pow_le_pow_left₀ (abs_nonneg z) shape 2
    rw [sq_abs] at zPow
    rw [val]
    calc |a⁻¹^2-z^2| ≤ a⁻¹^2+z^2 := by simpa using bnd
         _ ≤ (C*Y^5)^2+Q := add_le_add invPow (zPow.trans y2)
         _ = B*Q := by dsimp [B,Q]; ring
  have K : |k|≤M*Q := by
    have val : k=1/2-z*F-2*l := by linarith
    have prod := mul_le_mul shape df (abs_nonneg _) y0.le
    have e : |z*F|≤4*Q := by
      rw [← abs_mul] at prod
      nlinarith only [prod,y2]
    rw [val]
    calc |1/2-z*F-2*l| ≤ |1/2-z*F|+|2*l| := abs_sub _ _
         _ ≤ (|(1:ℝ)/2|+|z*F|)+|2*l| := by gcongr; exact abs_sub _ _
         _ ≤ M*Q := by
           rw [abs_mul (2:ℝ) l,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<1/2)]
           dsimp [M]; nlinarith only [e,L,q1]
  let H := M*Q
  have h1 : 1≤H := one_le_mul_of_one_le_of_one_le m1 q1
  have h0 : 0≤H := zero_le_one.trans h1
  have LB : |l|≤H := L.trans (mul_le_mul_of_nonneg_right (show B≤M by dsimp [M]; linarith) (zero_le_one.trans q1))
  have fB : |F|≤H := df.trans (mul_le_mul (show 4≤M by dsimp [M]; linarith) yq y0.le (by linarith))
  have zB : |z|≤H := shape.trans (yq.trans (le_mul_of_one_le_left (zero_le_one.trans q1) m1))
  have limit : 18*H^3=18*M^3*Y^30 := by dsimp [H,Q]; ring
  change _≤18*M^3*Y^30 ∧ _≤18*M^3*Y^30
  rw [← limit]
  constructor
  · rw [abs_mul]
    calc |F| * |k| ≤ H*H := mul_le_mul fB K (abs_nonneg _) h0
         _ ≤ 18*H^3 := by nlinarith only [mul_nonneg (sq_nonneg H) (sub_nonneg.mpr h1),sq_nonneg H]
  · have plus : |k+l| ≤ 2*H := (abs_add_le k l).trans (by linarith [K,LB])
    have minus : |k-l| ≤ 2*H := (abs_sub k l).trans (by linarith [K,LB])
    calc |2*F*k*l-4*z*(k-l)*(k+l)| ≤ |2*F*k*l|+|4*z*(k-l)*(k+l)| := abs_sub _ _
         _ ≤ 2*H*H*H+4*H*(2*H)*(2*H) := by
           norm_num only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_nonneg (show (0:ℝ)≤4 by norm_num)]
           gcongr
         _ = 18*H^3 := by ring

private theorem round_line_inward_fluxes {a f : ℝ → ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (pos : ∀ t, 0<a t)
    (sol : ∀ t, SolitonOnRay a a a f t) :
    let k := radialK f
    let l := angularK f
    let w := orbitWeight a a a f
    SmallLeft univ (scalarFlux k (deriv f) w) ∧ SmallLeft univ (pinchingFlux k l (deriv f) (logRate a) w) := by
  let w := orbitWeight a a a f
  let U := fun t => -Real.log (w (-t))
  let P := fun t => -orbitDrift a a a f (-t)
  let z := fun t => -logRate a (-t)
  let L := fun t => Real.log (a (-t))
  let acc := fun t => 1/2+3*z t^2
  have pw (t : ℝ) : 0<w t := mul_pos (mul_pos (mul_pos (pos t) (pos t)) (pos t)) (Real.exp_pos _)
  have rev (t : ℝ) : HasDerivAt (fun j : ℝ => -j) (-1) t := (hasDerivAt_id t).neg
  have du (t : ℝ) : HasDerivAt U (P t) t := by
    have da := sa.differentiable (by simp) (-t)
    have dw := weight_rate da da da (sf.differentiable (by simp) (-t)) (pos _) (pos _) (pos _)
    convert (((dw.log (pw _).ne').comp t (rev t)).neg) using 1 <;> try rfl
    change -(deriv f (-t)-logRate a (-t)-logRate a (-t)-logRate a (-t)) = -((w (-t)*_ / w (-t))*(-1))
    field_simp [(pw (-t)).ne']; ring
  have dp (t : ℝ) : HasDerivAt P (acc t) t := by
    have d := orbitDrift_rate sa sa sa sf (pos _) (pos _) (pos _) (sol (-t))
    convert ((d.comp t (rev t)).neg) using 1 <;> try rfl
    dsimp [acc,z]; ring
  have dl (t : ℝ) : HasDerivAt L (z t) t := by
    convert ((((sa.differentiable (by simp) (-t)).hasDerivAt.log (pos _).ne').comp t (rev t))) using 1 <;> try rfl
    change -(deriv a (-t)/a (-t)) = (deriv a (-t)/a (-t))*(-1)
    ring
  obtain ⟨φ,C,far,hC,big,bound⟩ := inward_drift_sequence du dp dl (fun _ => le_rfl)
  let ψ := fun t => -φ t
  let Y := fun t => Real.exp (U (φ t)/32)
  have back : Tendsto ψ atTop atBot := tendsto_neg_atTop_atBot.comp far
  let M := 10+2*(C^2+1)
  let B := fun t => 18*M^3/Y t^2
  have lim : Tendsto B atTop (𝓝 0) := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp big).const_div_atTop _
  have small : ∀ᶠ t in atTop,
      |scalarFlux (radialK f) (deriv f) w (ψ t)| ≤ B t ∧
      |pinchingFlux (radialK f) (angularK f) (deriv f) (logRate a) w (ψ t)| ≤ B t := by
    filter_upwards [bound,big.eventually_ge_atTop 1] with t h hy
    obtain ⟨pbound,zbound,invBound⟩ := h
    have inv : (a (ψ t))⁻¹ ≤ C*Y t^5 := by simpa only [L,Real.exp_neg,Real.exp_log (pos _)] using invBound
    have hz : |logRate a (ψ t)|≤Y t := by simpa only [z,abs_neg] using zbound
    have hf : |deriv f (ψ t)|≤4*Y t := by
      have eq : deriv f (ψ t)= -P (φ t)+3*logRate a (ψ t) := by dsimp [P,orbitDrift,ψ]; ring
      rw [eq]
      apply (abs_add_le _ _).trans
      rw [abs_neg,abs_mul,abs_of_pos (by norm_num : 0<(3:ℝ))]
      linarith only [pbound,hz]
    have wt : w (ψ t)*(Y t)^32=1 := by
      have scaled : (Y t)^32 = Real.exp (U (φ t)) := by
        rw [show U (φ t) = (32:ℕ)*(U (φ t)/32) by ring,Real.exp_nat_mul]
      rw [scaled,show U (φ t)= -Real.log (w (ψ t)) from rfl,Real.exp_neg,Real.exp_log (pw _),mul_inv_cancel₀ (pw _).ne']
    have P0 : 0<Y t := Real.exp_pos _
    have bm : w (ψ t)*(18*M^3*Y t^30)=B t := by
      apply (eq_div_iff (pow_ne_zero _ P0.ne')).mpr
      linear_combination (norm := ring_nf) (18*M^3)*wt
    obtain ⟨_,val,tan⟩ := round_curvature_values sa (pos _) (sol (ψ t))
    obtain ⟨bs,bp⟩ := inward_flux_bound (pos _) hy hC inv hz hf val rfl tan
    constructor
    · change |w (ψ t)*_|≤_
      rw [abs_mul,abs_of_pos (pw _),← bm]
      exact mul_le_mul_of_nonneg_left bs (pw _).le
    · change |w (ψ t)*_|≤_
      rw [abs_mul,abs_of_pos (pw _),← bm]
      exact mul_le_mul_of_nonneg_left bp (pw _).le
  exact ⟨smallLeft_of_subsequence back (squeeze_zero_norm' (small.mono fun _ h => h.1) lim),
    smallLeft_of_subsequence back (squeeze_zero_norm' (small.mono fun _ h => h.2) lim)⟩

/-- A complete principal line of round orbits cannot have a conical end.
The inward endpoint has no assumed curvature or metric asymptotics. -/
theorem no_round_conical_line {a f r : ℝ → ℝ} {A : ℝ}
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (ea : AxisEnd a A) (ray : CanonicalRay r f)
    (pos : ∀ t, 0<a t) (sol : ∀ t, SolitonOnRay a a a f t) : False := by
  obtain ⟨leftS,leftP⟩ := round_line_inward_fluxes sa sf pos sol
  have one := unit_slope_of_round_fluxes isOpen_univ convex_univ (subset_univ _) sa sf ea ray
    (fun t _ => pos t) (fun t _ => sol t) leftS leftP
  subst A
  have flat := gaussian_profile_of_unit_slope sa sf ea ray (fun t _ => pos t) (fun t _ => sol t)
  let x := deriv a
  let w := fun t => a t*Real.exp (-f t)
  let u := fun t => x t-1
  let J := fun t => w t*deriv x t
  let p := fun t => (w t)⁻¹
  let q := fun t => w t*(2*x t*(x t+1)/(a t)^2)
  have pw (t : ℝ) : 0<w t := mul_pos (pos t) (Real.exp_pos _)
  have cw : Continuous w := sa.continuous.mul (Real.continuous_exp.comp sf.continuous.neg)
  have cx := (contDiff_infty_iff_deriv.mp sa).2
  have reg (t : ℝ) : ContinuousAt p t ∧ ContinuousAt q t := by
    have h := cx.continuous.continuousAt (x := t)
    exact ⟨cw.continuousAt.inv₀ (pw t).ne',cw.continuousAt.mul
      (((continuousAt_const.mul h).mul (h.add continuousAt_const)).div (sa.continuous.continuousAt.pow 2)
      (pow_ne_zero _ (pos t).ne'))⟩
  have rates (t : ℝ) : HasDerivAt u (p t*J t) t ∧ HasDerivAt J (q t*u t) t := by
    constructor
    · convert ((cx.differentiable (by simp) t).hasDerivAt.sub_const 1) using 1
      dsimp [p,J,x]; field_simp [(pw t).ne']
    · exact speed_flux_rate sa sf (Eventually.of_forall fun z => ⟨pos z,sol z⟩)
  have tail : ∀ᶠ t in atTop, u t=0 := (eventually_gt_atTop (0:ℝ)).mono fun t h => sub_eq_zero.mpr (flat t h).1
  have allOne (s : ℝ) : deriv a s=1 := sub_eq_zero.mp
    (zero_pair_of_zero_tail (s := s) (fun t _ => reg t) (fun t _ => rates t) (fun t _ => inv_ne_zero (pw t).ne') tail).1
  let T := -a 0-1
  have neg : T<0 := by dsimp [T]; linarith [pos 0]
  obtain ⟨t,_,cmp⟩ := exists_deriv_eq_slope a neg sa.continuous.continuousOn
    (sa.differentiable (by simp)).differentiableOn
  rw [allOne,eq_div_iff (sub_pos.mpr neg).ne'] at cmp
  change 1*(0-(-a 0-1))=a 0-a T at cmp
  linarith only [cmp,pos T]

end TwoRadius.Orbit
