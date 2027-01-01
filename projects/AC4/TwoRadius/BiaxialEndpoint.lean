import TwoRadius.FiniteOrbitEndpoint
import TwoRadius.InfiniteOrbitEndpoint

open Filter Set Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

/-- If the two equal radii have larger limiting slope, the ratio to the
third radius stays separated from one up to any chosen regular point. -/
theorem biaxial_axis_bound {a b f : ℝ → ℝ} {s A B : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, s≤t → 0<a t) (pb : ∀ t, s≤t → 0<b t)
    (sol : ∀ t, s≤t → SolitonOnRay a a b f t)
    (ea : AxisEnd a A) (eb : AxisEnd b B)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4))) (ba : B<A) : A/B≤a s/b s := by
  let y := fun t => a t/b t-1
  let w := orbitWeight a a b f
  let J := axisFlux w a b
  have dy {t : ℝ} (ht : s≤t) : HasDerivAt y (a t/b t*(logRate a t-logRate b t)) t := by
    convert (((sa.differentiable (by simp) t).hasDerivAt.div
      (sb.differentiable (by simp) t).hasDerivAt (pb t ht).ne').sub_const 1) using 1
    unfold logRate; field_simp [(pa t ht).ne',(pb t ht).ne']
  have sign (t : ℝ) (ht : s<t) (j : J t<0) : deriv y t≤0 := by
    have pw : 0<w t := mul_pos (mul_pos (mul_pos (pa t ht.le) (pa t ht.le)) (pb t ht.le)) (Real.exp_pos _)
    rw [(dy ht.le).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos (pa t ht.le) (pb t ht.le)).le (neg_of_mul_neg_right j pw.le).le
  have fy : Tendsto y atTop (𝓝 (A/B-1)) := by
    apply ((ea.length.div eb.length eb.pos.ne').sub_const 1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [y]; rw [div_div_div_cancel_right₀ ht.ne']
  have fj : Tendsto J atTop (𝓝 0) := by
    unfold J axisFlux w
    simpa only [sub_zero,mul_zero] using (weight_zero ea ea eb ef).mul (ea.rate_zero.sub eb.rate_zero)
  have force (t : ℝ) (ht : s<t) (hy : 0<y t) : 0<deriv J t := by
    have ord := (one_lt_div (pb t ht.le)).mp (sub_pos.mp hy)
    exact (triaxial_flux_signs sa sa sb sf (pa t ht.le) (pa t ht.le) (pb t ht.le) (sol t ht.le)).2 ord le_rfl
  have pos := sub_pos.mpr ((one_lt_div eb.pos).mpr ba)
  have Bnd := inward_two_gaps (s := s) (y := y) (z := y) (J := J) (K := J)
    (fun t ht => (dy ht).differentiableAt) (fun t ht => (dy ht).differentiableAt)
    sign sign (fun t ht hy _ => ⟨force t ht hy,force t ht hy⟩) fj fj fy fy pos pos
  simpa [y] using Bnd.1

/-- A nonround biaxial SU(2) end whose simple axis is shorter cannot be
filled by a line of positive principal orbits. -/
theorem no_biaxial_line {a b f : ℝ → ℝ} {A B : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, 0<a t) (pb : ∀ t, 0<b t) (sol : ∀ t, SolitonOnRay a a b f t)
    (ea : AxisEnd a A) (eb : AxisEnd b B)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4))) (ba : B<A) : False := by
  apply no_line_of_increasing_flux sa sa sb sf pa pa pb sol ea ea eb ef
  intro t
  have hh := biaxial_axis_bound (s := t) sa sb sf (fun j _ => pa j) (fun j _ => pb j)
    (fun j _ => sol j) ea eb ef ba
  exact (triaxial_flux_signs sa sa sb sf (pa t) (pa t) (pb t) (sol t)).2
    ((one_lt_div (pb t)).mp (((one_lt_div eb.pos).mpr ba).trans_le hh)) le_rfl

/-- At a smooth finite endpoint the simple short axis collapses and the
two horizontal directions have positive length. A fixed point is excluded
by its round tangent sphere. -/
theorem short_axis_collapses {a b f : ℝ → ℝ} {A B : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, 0<t → 0<a t) (pb : ∀ t, 0<t → 0<b t) (sol : ∀ t, 0<t → SolitonOnRay a a b f t)
    (ea : AxisEnd a A) (eb : AxisEnd b B)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4))) (ba : B<A)
    (ep : FiniteOrbitEndpoint a a b) : 0<a 0 ∧ b 0=0 := by
  cases ep with
  | sphereA z h => exact False.elim (h.1.ne' z)
  | sphereB z h => exact False.elim (h.1.ne' z)
  | sphereC z h => exact ⟨h.1,z⟩
  | point hz hd =>
    have bound {t : ℝ} (ht : 0<t) := biaxial_axis_bound (s := t) sa sb sf
      (fun j h => pa j (ht.trans_le h)) (fun j h => pb j (ht.trans_le h))
      (fun j h => sol j (ht.trans_le h)) ea eb ef ba
    have slope {u : ℝ → ℝ} (smooth : ContDiff ℝ ∞ u) (z : u 0=0) :
        Tendsto (fun t => u t/t) (𝓝[>] 0) (𝓝 (deriv u 0)) := by
      simpa [z,div_eq_inv_mul,smul_eq_mul] using
        (smooth.differentiable (by simp) 0).hasDerivAt.tendsto_slope_zero_right
    have near : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
    have cmp := le_of_tendsto_of_tendsto ((slope sb hz.2.2).const_mul (A/B)) (slope sa hz.1)
      (near.mono fun t (ht : 0<t) => by
        dsimp; rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ (pb t ht)).mp (bound ht)) ht.le)
    rw [← hd.2.2] at cmp
    have strict := mul_lt_mul_of_pos_right ((one_lt_div eb.pos).mpr ba) hd.1
    rw [one_mul] at strict
    exact False.elim (strict.not_ge cmp)

end TwoRadius.Orbit
