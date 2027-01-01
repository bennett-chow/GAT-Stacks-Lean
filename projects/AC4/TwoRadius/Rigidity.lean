import TwoRadius.RadialBarriers
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology
namespace TwoRadius.Orbit
open Formula

namespace BoundaryData
variable {g : Profile} {Z : ℝ → ℝ} (h : BoundaryData g Z) (o : Equations g)
include h o

/-- The two nodal intervals exclude z < -1, including when f-2 vanishes at
a finite endpoint of one of the intervals. -/
theorem nodal_nonnegative {s : ℝ} (hs : 0 < s) : 0 ≤ nodal Z s := by
  obtain ⟨sf,m⟩ := h.comparisonField o
  have hp (t : ℝ) : g.value p t = g.e t * (g.a t * g.a t) * (g.b t)⁻¹ := rfl
  apply oneZeroComparison o.comparisonEquation (h.solves_nodal o) h.regular_nodal.continuous
    (fun _ ht => ell_pos o ht) (sf := sf) _ _ _ h.end_comparison _ _ s hs
  · intro t ht ht'
    rw [hp]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (m.left t ht.le ht')
      (mul_pos (o.a_pos t ht) (o.a_pos t ht))) (inv_pos.mpr (o.b_pos t ht))
  · intro t ht
    rw [hp]
    have ht' := m.root_pos.trans ht
    exact mul_pos (mul_pos (m.right t ht) (mul_pos (o.a_pos t ht') (o.a_pos t ht')))
      (inv_pos.mpr (o.b_pos t ht'))
  · rw [hp,m.root,zero_mul,zero_mul]
  · filter_upwards [h.end_z] with t ht
    unfold nodal
    linarith
  · intro t ht hn
    obtain ⟨k,hk,hkt,hq,hD⟩ := h.second_barrier o ht hn
    exact ⟨k,hk,hkt,hq,fun t ht => h.ordered_potentials o (hk.trans_lt ht) (hD t ht)⟩

private theorem factor_pos {s : ℝ} (hs : 0 < s) :
    0 < 2*g.value u s+g.value x s*Z s := by
  linarith only [h.shape_sum o hs, (h.shape s hs).1]

omit o in
private theorem potential_value {s : ℝ} (hs : 0 < s) :
    g.value V s = 2*(2*g.value u s+g.value x s*Z s)*(1-Z s)*((g.a s)⁻¹)^2 := by
  rw [h.interior_z s hs]
  change ((2 : ℕ) : ℝ)*(((2 : ℕ) : ℝ)*g.value u s+g.value x s*g.value z s)*
    (((1 : ℕ) : ℝ)-g.value z s)*((g.a s)⁻¹*(g.a s)⁻¹) = _
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_two]

/-- The weighted nodal flux vanishes at both ends. Having excluded negative
nodal values, its derivative has one sign, so the flux vanishes identically. -/
theorem nodal_flux_zero {s : ℝ} (hs : 0 ≤ s) :
    g.value ell s * deriv (nodal Z) s = 0 := by
  have eqn := h.solves_nodal o
  apply zero_of_flux ((h.continuous_ell o).mul h.regular_nodal.continuous_deriv_one.continuousOn)
    _ h.end_nodal (fun t ht => (eqn.flux t ht).differentiableAt) _ hs
  · change g.w 0 * _ * _ = 0
    rw [h.bolt_w,zero_mul,zero_mul]
  · intro t ht
    change deriv (fun r => g.value ell r * deriv (nodal Z) r) t ≤ 0
    rw [(eqn.flux t ht).deriv,neg_nonpos,h.potential_value ht]
    exact mul_nonneg (mul_nonneg (ell_pos o ht).le
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h.factor_pos o ht).le)
        (sub_nonneg.mpr (h.upper_z t ht))) (sq_nonneg _))) (h.nodal_nonnegative o ht)

/-- Proposition st:kahler in nodal variables. -/
theorem ratio_one {s : ℝ} (hs : 0 < s) : Z s = 1 := by
  have eqn := h.solves_nodal o
  have deriv_zero : (Ioi (0 : ℝ)).EqOn (deriv (nodal Z)) 0 := by
    intro t ht
    exact (mul_eq_zero.mp (h.nodal_flux_zero o (le_of_lt ht))).resolve_left (ell_pos o ht).ne'
  obtain ⟨t,ht,hzt⟩ := ((eventually_gt_atTop (0 : ℝ)).and h.end_z).exists
  have same := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
    (fun r hr => (eqn.diff r hr).differentiableWithinAt) deriv_zero hs ht
  have hq : 0 < nodal Z s := by rw [same]; unfold nodal; linarith
  have localZero : (fun r => g.value ell r * deriv (nodal Z) r) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hs] with r hr using h.nodal_flux_zero o hr.le
  have prod := (eqn.flux s hs).deriv
  rw [localZero.deriv_eq, deriv_const] at prod
  apply le_antisymm (h.upper_z s hs)
  by_contra! hz
  have hv : 0 < g.value V s := by
    rw [h.potential_value hs]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (h.factor_pos o hs)) (sub_pos.mpr hz))
      (sq_pos_of_pos (inv_pos.mpr (o.a_pos s hs)))
  linarith only [prod,mul_pos (mul_pos (ell_pos o hs) hv) hq]

end BoundaryData

/-- Two-radius ODE rigidity on the principal interval, from the orbit equations
and the explicit bolt, end and shape hypotheses of Section 5. -/
theorem radius_rigidity {g : Profile} {Z : ℝ → ℝ} (o : Equations g) (h : BoundaryData g Z)
    {s : ℝ} (hs : 0 < s) : g.a s * deriv g.a s = g.b s := by
  have hz := (h.interior_z s hs).symm.trans (h.ratio_one o hs)
  change g.α s * (g.a s * g.a s) * (g.b s)⁻¹ = 1 at hz
  field_simp [(o.b_pos s hs).ne'] at hz
  rw [o.radius_derivative hs]
  linarith only [hz]

end TwoRadius.Orbit
