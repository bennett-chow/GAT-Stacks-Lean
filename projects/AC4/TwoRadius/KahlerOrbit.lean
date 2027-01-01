import TwoRadius.ConeEstimates

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

/-- The moment coordinate, with the additive constant fixed at the unit bolt. -/
noncomputable def Profile.moment (g : Profile) (s : ℝ) := (g.a s^2-4)/2

theorem constant_on_segment {f : ℝ → ℝ} {l r : ℝ} (hl : l≤r)
    (hc : ContinuousOn f (Icc l r)) (hd : ∀ s ∈ Ioo l r, HasDerivAt f 0 s) : f r=f l := by
  rcases hl.eq_or_lt with rfl|h
  · rfl
  · obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f h hc
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    rw [(hd s hs).deriv] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')

namespace Equations
variable {g : Profile} (o : Equations g)
  (k : ∀ s, 0<s → g.a s*deriv g.a s=g.b s)
include o k

theorem horizontal_rate {s : ℝ} (hs : 0<s) : g.α s=g.b s/g.a s^2 := by
  have h := k s hs
  rw [o.radius_derivative hs] at h
  apply (eq_div_iff (pow_ne_zero _ (o.a_pos s hs).ne')).mpr
  linarith only [h]

theorem moment_rate {s : ℝ} (hs : 0<s) : HasDerivAt g.moment (g.b s) s := by
  unfold Profile.moment
  convert ((((o.radius_a s hs).pow 2).sub_const 4).div_const 2) using 1
  have h := k s hs; rw [o.radius_derivative hs] at h; linarith only [h]

theorem vertical_rate {s : ℝ} (hs : 0<s) :
    2*deriv g.b s=g.F s*g.b s+4-2*g.b s^2/g.a s^2-g.a s^2/2 := by
  let j := D*α-Formula.b
  have zero : g.value j =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    change (g.a t*g.a t)*g.α t-g.b t=0
    have hh := k t ht; rw [o.radius_derivative ht] at hh; linarith only [hh]
  have hd := (o.hasDerivAt j hs).deriv
  rw [zero.deriv_eq,deriv_const] at hd
  unfold j at hd
  simp only [Profile.value,D,Formula.sq,Formula.a,Formula.b,Formula.α,dot_sub,dot,velocity,
    c,ia,Formula.P,eval_sub,eval,Profile.state,Nat.cast_ofNat] at hd
  rw [o.drift s hs,o.horizontal_rate k hs] at hd
  rw [(o.radius_b s hs).deriv]
  field_simp [(o.a_pos s hs).ne'] at hd ⊢
  linear_combination (norm := ring_nf) hd

theorem speed_wronskian {s : ℝ} (hs : 0<s) :
    HasDerivAt (TwoRadius.wronskian g.w g.b g.F) 0 s := by
  apply HasDerivAt.congr_of_eventuallyEq _ (o.wronskian_jet hs w Formula.b F)
  convert o.hasDerivAt (Formula.wr w Formula.b F) hs using 1
  orbit_simp
  rw [o.horizontal_rate k hs]
  field_simp [(o.a_pos s hs).ne']; ring

end Equations

namespace SignedBolt
variable {g : Profile} {n : ℕ} (bolt : SignedBolt g n) (o : Equations g)
    (k : ∀ s, 0<s → g.a s*deriv g.a s=g.b s)

include bolt o k
theorem speed_multiple : ∃ U : ℝ, ∀ s, 0≤s → g.F s=U*g.b s := by
  obtain ⟨_,_,b⟩ := bolt.factors o
  have hc : Continuous (TwoRadius.wronskian g.w g.b g.F) :=
    (b.smooth_b.continuous.mul (b.w_cont.mul (b.smooth_F.continuous_deriv (by simp)))).sub
      (b.smooth_F.continuous.mul (b.w_cont.mul (b.smooth_b.continuous_deriv (by simp))))
  have wr {s : ℝ} (hs : 0<s) : TwoRadius.wronskian g.w g.b g.F s=0 := by
    rw [constant_on_segment hs.le hc.continuousOn (fun t ht => o.speed_wronskian k ht.1)]
    simp [TwoRadius.wronskian,b.w_zero]
  have rat {s : ℝ} (hs : 0<s) : HasDerivAt (fun t => g.F t/g.b t) 0 s := by
    convert ((b.smooth_F.differentiable (by simp) s).hasDerivAt.div
      (b.smooth_b.differentiable (by simp) s).hasDerivAt (o.b_pos s hs).ne') using 1
    have hh := wr hs
    unfold TwoRadius.wronskian at hh
    have he : g.w s*(deriv g.F s*g.b s-g.F s*deriv g.b s)=0 := by linarith only [hh]
    rw [(mul_eq_zero.mp he).resolve_left (o.w_pos s hs).ne',zero_div]
  have agree {s t : ℝ} (hs : 0<s) (hst : s≤t) : g.F t/g.b t=g.F s/g.b s :=
    constant_on_segment hst (fun x hx => (rat (hs.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun _ hx => rat (hs.trans hx.1))
  refine ⟨g.F 1/g.b 1,fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl|h
  · rw [b.potential_zero,b.b_zero,mul_zero]
  · apply (div_eq_iff (o.b_pos s h).ne').mp
    rcases le_total 1 s with h1|h1
    · exact agree zero_lt_one h1
    · exact (agree h h1).symm

end SignedBolt
end TwoRadius.Orbit
