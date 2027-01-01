import TwoRadius.SmoothBolt

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

private theorem extend_zero {u v : ℝ → ℝ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (h : ∀ t, 0 < t → u t = v t) : u 0 = v 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hu.tendsto.mono_left nhdsWithin_le_nhds)
    (hv.tendsto.mono_left nhdsWithin_le_nhds)
    (show u =ᶠ[𝓝[>] 0] v from eventually_nhdsWithin_of_forall h)

/-- Smooth functions agreeing for positive radii have the same derivative at the bolt. -/
theorem deriv_eq_at_bolt {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : ∀ t, 0 < t → u t = v t) : deriv u 0 = deriv v 0 := by
  apply extend_zero (hu.continuous_deriv (by norm_num)).continuousAt (hv.continuous_deriv (by norm_num)).continuousAt
  intro t ht
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds ht] with r hr using h r hr

private theorem radius2 {g : Profile} (o : Equations g) (j : Formula) {s : ℝ} (hs : 0<s) :
    deriv (deriv (g.value j)) s = g.value j.dot.dot s :=
  (o.eventually_deriv hs j).deriv_eq.trans (o.hasDerivAt j.dot hs).deriv

namespace SmoothBolt
variable {g : Profile} {B C : ℝ → ℝ} {n : ℕ} (b : SmoothBolt g B C n) (o : Equations g)
include b o

/-- Horizontal acceleration at the bolt, retaining arbitrary integer circle weight. -/
theorem horizontal_jet : deriv (deriv g.a) 0 = 2/g.a 0 - g.a 0/4 := by
  let R := fun s => (g.F s-deriv g.a s/g.a s)*deriv g.a s - deriv g.b s*C s/B s +
    4/g.a s - 2*g.a s*(g.b s/g.a s^2)^2-g.a s/2
  have ha := b.a_smooth
  have had := (contDiff_infty_iff_deriv.mp ha).2
  have hb := b.smooth_b
  have hbd := (contDiff_infty_iff_deriv.mp hb).2
  have hF := b.smooth_F
  have hC := b.C_smooth
  have hB := b.B_smooth
  have na : ∀ t, g.a t ≠ 0 := fun t => (b.a_positive t).ne'
  have nb : ∀ t, B t ≠ 0 := fun t => (b.B_positive t).ne'
  have hc : ContDiff ℝ ∞ R := by unfold R; fun_prop (disch := first | assumption | exact pow_ne_zero _ (b.a_positive _).ne' | intro t; exact pow_ne_zero _ (b.a_positive _).ne')
  have eqn := extend_zero (had.continuous_deriv (by simp)).continuousAt hc.continuous.continuousAt (fun t ht => by
    rw [show deriv (deriv g.a) t = _ from radius2 o a ht]
    unfold R
    rw [o.radius_derivative ht,(o.radius_b t ht).deriv]
    orbit_simp
    rw [o.drift t ht]
    have he := (b.a_factor t).symm.trans (o.radius_derivative ht)
    rw [b.b_factor t]
    field_simp [na t,nb t]
    linear_combination (norm := ring_nf) 2*(g.a t)^3 * g.β t * he)
  change deriv (deriv g.a) 0 = _ at eqn
  dsimp only [R] at eqn
  rw [b.a'_zero,b.b_zero,b.b'_zero,b.circle_weight, b.a''_zero] at eqn
  simp [b.n_pos.ne'] at eqn
  field_simp [na 0] at eqn ⊢
  rw [b.a''_zero]
  nlinarith

private noncomputable abbrev verticalRhs (g : Profile) (s : ℝ) :=
  (g.F s-2*(deriv g.a s/g.a s))*deriv g.b s
    +(2*(g.b s/g.a s^2)^2-1/2)*g.b s

private theorem vertical_regular {s : ℝ} (hs : 0<s) : deriv (deriv g.b) s = verticalRhs g s := by
  rw [show deriv (deriv g.b) s = _ from radius2 o Formula.b hs]
  unfold verticalRhs
  rw [o.radius_derivative hs,(o.radius_b s hs).deriv]
  orbit_simp
  rw [o.drift s hs]
  field_simp [(b.a_positive s).ne']; ring

omit o in
private theorem vertical_smooth : ContDiff ℝ ∞ (verticalRhs g) := by
  have := b.smooth_F
  have := b.smooth_b
  have := (contDiff_infty_iff_deriv.mp b.smooth_b).2
  have := b.a_smooth
  have := (contDiff_infty_iff_deriv.mp b.a_smooth).2
  have hne : ∀ t, g.a t ≠ 0 := fun t => (b.a_positive t).ne'
  unfold verticalRhs
  fun_prop (disch := first | assumption | exact pow_ne_zero _ (b.a_positive _).ne' | intro t; exact pow_ne_zero _ (b.a_positive _).ne')

theorem vertical_second : deriv (deriv g.b) 0 = 0 := by
  have eqn := extend_zero ((contDiff_infty_iff_deriv.mp b.smooth_b).2.continuous_deriv (by simp)).continuousAt
    (b.vertical_smooth.continuous.continuousAt) (fun _ ht => b.vertical_regular o ht)
  simpa [verticalRhs,b.potential_zero,b.a'_zero,b.b_zero] using eqn

/-- The differentiated vertical equation determines the cubic bolt coefficient. -/
theorem vertical_third : deriv (deriv (deriv g.b)) 0 =
    n*(deriv g.F 0-2*deriv (deriv g.a) 0/g.a 0-1/2) := by
  have ha := b.a_smooth
  have hd := (contDiff_infty_iff_deriv.mp ha).2
  have hb := b.smooth_b
  have hbd := (contDiff_infty_iff_deriv.mp hb).2
  have hna := (b.a_positive 0).ne'
  have slope := (hd.differentiable (by simp) 0).hasDerivAt.div
    (ha.differentiable (by simp) 0).hasDerivAt hna
  have h1 := ((b.smooth_F.differentiable (by simp) 0).hasDerivAt.sub (slope.const_mul 2)).mul
    (hbd.differentiable (by simp) 0).hasDerivAt
  let L := fun s => 2*(g.b s/g.a s^2)^2-1/2
  have hL : DifferentiableAt ℝ L 0 := by
    have hL' : ContDiff ℝ ∞ L := by unfold L; fun_prop (disch := intro t; exact pow_ne_zero _ (b.a_positive t).ne')
    exact hL'.differentiable (by simp) 0
  have h2 := hL.hasDerivAt.mul (hb.differentiable (by simp) 0).hasDerivAt
  rw [deriv_eq_at_bolt (contDiff_infty_iff_deriv.mp hbd).2 b.vertical_smooth (fun _ ht => b.vertical_regular o ht)]
  rw [show deriv (verticalRhs g) 0 = _ from (h1.add h2).deriv]
  simp [L,b.a'_zero,b.b_zero,b.b'_zero,b.potential_zero]
  field_simp [hna]; ring

end SmoothBolt
end TwoRadius.Orbit
