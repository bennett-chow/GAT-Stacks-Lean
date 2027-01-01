import TwoRadius.SmoothDivision
import TwoRadius.BoltInputs

open Set Filter Topology
open scoped ContDiff
namespace TwoRadius.Orbit
open Formula

/-- Ordinary smooth metric/potential profiles in signed distance at a singular
sphere. The isotropy representation supplies the positive integer n=b'(0).
The orbit equations are imposed only on positive arclength. -/
structure SignedBolt (g : Profile) (n : ℕ) : Prop where
  a_smooth : ContDiff ℝ ∞ g.a
  b_smooth : ContDiff ℝ ∞ g.b
  e_smooth : ContDiff ℝ ∞ g.e
  a_even : Function.Even g.a
  b_odd : Function.Odd g.b
  e_even : Function.Even g.e
  horizontal_positive : 0 < g.a 0
  weight_positive : 0 < n
  collapse_rate : deriv g.b 0 = n
  potential_rate : g.F = deriv g.e
  radial_weight : ∃ m : ℝ, 0 < m ∧ ∀ s, g.w s = m*g.a s^2*g.b s*Real.exp (-g.e s)

private theorem even_stationary {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (even : Function.Even f) :
    deriv f 0=0 := by
  have hd := (hf.differentiable (by simp) 0).hasDerivAt
  have hneg : HasDerivAt (fun t => f (-t)) (deriv f 0*(-1)) 0 := by
    simpa only [neg_zero] using (show HasDerivAt (fun t => f (-t)) (deriv f (-0)*(-1)) 0 from
      ((hf.differentiable (by simp) (-0)).hasDerivAt.comp 0 (hasDerivAt_id 0).neg))
  rw [show (fun t => f (-t)) = f from funext even] at hneg
  linarith only [hd.unique hneg]

/-- Smooth division constructs the signed factors, including their values at
zero. These factors are internal to the derivation of the bolt jets. -/
theorem SignedBolt.factors {g : Profile} {n : ℕ} (b : SignedBolt g n) (o : Equations g) :
    ∃ B C, SmoothBolt g B C n := by
  have bz : g.b 0=0 := by have hh := b.b_odd 0; rw [neg_zero] at hh; linarith
  obtain ⟨B,hB,B0,hb⟩ := smooth_division b.b_smooth bz
  obtain ⟨C,hC,_,ha⟩ := smooth_division (contDiff_infty_iff_deriv.mp b.a_smooth).2
    (even_stationary b.a_smooth b.a_even)
  have hn : 0<(n:ℝ) := by exact_mod_cast b.weight_positive
  refine ⟨B,C,b.a_smooth,b.e_smooth,hB,hC,?_,?_,hb,ha,b.potential_rate,?_,B0.trans b.collapse_rate,b.radial_weight⟩
  · intro s
    rcases lt_trichotomy s 0 with hs|rfl|hs
    · rw [← b.a_even s]; exact o.a_pos _ (neg_pos.mpr hs)
    · exact b.horizontal_positive
    · exact o.a_pos s hs
  · intro s
    rcases lt_trichotomy s 0 with hs|rfl|hs
    · have hh := o.b_pos (-s) (neg_pos.mpr hs)
      rw [b.b_odd s,hb] at hh
      exact pos_of_mul_neg_right (neg_pos.mp hh) hs.le
    · simpa [B0,b.collapse_rate] using hn
    · exact pos_of_mul_pos_right ((hb s) ▸ o.b_pos s hs) hs.le
  · rw [b.potential_rate]; exact even_stationary b.e_smooth b.e_even

end TwoRadius.Orbit
