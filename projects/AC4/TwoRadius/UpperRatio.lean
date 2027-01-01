import TwoRadius.OrbitOrder

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula
namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} {r v : ℝ}
    (b : SmoothBolt g B C n) (o : Equations g) (ac : ConicalSlopes g r v) (bounds : EndControl g)
include b o ac bounds

/-- The positive-part test for z-1 uses a bounded, monotone smooth cutoff.
Its flux vanishes at the bolt and at the AC end; no bound on z(0) is required. -/
theorem upper_ratio {s : ℝ} (hs : 0 < s) : g.regZ B C s ≤ 1 := by
  let Z := g.regZ B C
  let y := fun t => Z t-1
  let J := fun t => g.value ell t*deriv Z t
  have hZ : ContDiff ℝ ∞ Z := b.smooth_Z
  have dy (t) : HasDerivAt y (deriv Z t) t := (hZ.differentiable (by simp) t).hasDerivAt.sub_const 1
  have aQ {t : ℝ} (ht : 0<t) : (fun j => Z j+1) =ᶠ[𝓝 t] g.value q := by
    filter_upwards [lt_mem_nhds ht] with j hj
    change Z j+1 = g.value z j+((1:ℕ):ℝ)
    simp only [Nat.cast_one,b.Z_interior o hj, Z]
  have flux {t : ℝ} (ht : 0<t) : HasDerivAt J (-(g.value ell t*g.value V t*(Z t+1))) t := by
    rw [show Z t+1 = g.value q t from (aQ ht).eq_of_nhds]
    apply (o.nodalEquation.flux t ht).congr_of_eventuallyEq
    filter_upwards [(aQ ht).deriv] with j hj
    rw [((hZ.differentiable (by simp) j).hasDerivAt.add_const 1).deriv] at hj
    exact congrArg (g.value ell j * ·) hj
  have he : Continuous (g.value ell) := by
    change Continuous (fun t => g.w t*((g.b t*((g.a t)⁻¹*(g.a t)⁻¹))*(g.b t*((g.a t)⁻¹*(g.a t)⁻¹))))
    have ha := b.a_smooth.continuous.inv₀ (fun t => (b.a_positive t).ne')
    exact b.w_cont.mul ((b.smooth_b.continuous.mul (ha.mul ha)).mul (b.smooth_b.continuous.mul (ha.mul ha)))
  have hTail : Tendsto J atTop (𝓝 0) := by
    apply (bounds.fluxLimits o (fun _ ht => b.Z_interior o ht)).end_nodal.congr'
    filter_upwards with j
    change g.value ell j*deriv (fun t => Z t+1) j = _
    rw [((hZ.differentiable (by simp) j).hasDerivAt.add_const 1).deriv]
  have h := upper_from_flux (y := y) (J := J) (hZ.continuous.sub continuous_const)
    (he.mul (hZ.continuous_deriv (by simp))).continuousOn
    (fun t _ => (dy t).differentiableAt) (fun _ ht => (flux ht).differentiableAt) (by
      change _*(g.w 0*_ * _) = 0; rw [b.w_zero,zero_mul,zero_mul,mul_zero]) hTail (fun t ht => by
      rw [(dy t).deriv]; change 0 ≤ deriv Z t*(g.value ell t*deriv Z t)
      nlinarith only [mul_nonneg (BoundaryData.ell_pos o ht).le (sq_nonneg (deriv Z t))]) (fun t ht hy => by
      rw [(flux ht).deriv]
      have hz : 1 < Z t := sub_pos.mp hy
      have hz' : 1 < g.value z t := (b.Z_interior o ht) ▸ hz
      have hu := (b.axis_order o ac bounds ht).2
      have hx := BoundaryData.x_pos o ht
      have hv : g.value V t < 0 := by
        change ((2:ℕ):ℝ)*(((2:ℕ):ℝ)*g.value u t+g.value x t*g.value z t)*
          (((1:ℕ):ℝ)-g.value z t)*((g.a t)⁻¹*(g.a t)⁻¹) < 0
        simp only [Nat.cast_ofNat,Nat.cast_one]
        have hp := mul_pos hx (lt_trans zero_lt_one hz')
        have hna := inv_pos.mpr (b.a_positive t)
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hz')) (mul_pos hna hna)
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (BoundaryData.ell_pos o ht) hv)
        (by linarith))) hs
  exact sub_nonpos.mp h

end SmoothBolt
end TwoRadius.Orbit
