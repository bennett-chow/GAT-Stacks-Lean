import TwoRadius.Orbit
import TwoRadius.Sturm
import TwoRadius.BarrierAlgebra

open Set Filter Topology
namespace TwoRadius.Orbit
open Formula

namespace Formula
noncomputable abbrev y₄ := D-4
noncomputable abbrev H := 4 + const (4/3)*(1-x) + const (8/15)*sq (1-x)
noncomputable abbrev yH := D-H
noncomputable abbrev V := 2*(2*u+x*z)*(1-z)*sq ia
noncomputable abbrev U := const (3/2) + (6*x-8)*sq ia + sq (β-2*α)
abbrev sumFlux := w*(α+β)
end Formula

section EvalRules
variable {X : Coord → ℝ} (j k : Formula)
theorem eval_add : (j+k).eval X = j.eval X+k.eval X := rfl
theorem eval_mul : (j*k).eval X = j.eval X*k.eval X := rfl
theorem eval_sub : (j-k).eval X = j.eval X-k.eval X := rfl
theorem eval_neg : (-j).eval X = -j.eval X := rfl
theorem eval_nat (n : ℕ) : (OfNat.ofNat n : Formula).eval X = (n : ℝ) := rfl
theorem dot_add : (j+k).dot = j.dot+k.dot := rfl
theorem dot_mul : (j*k).dot = j.dot*k+j*k.dot := rfl
theorem dot_sub : (j-k).dot = j.dot-k.dot := rfl
theorem dot_neg : (-j).dot = -j.dot := rfl
theorem dot_nat (n : ℕ) : (OfNat.ofNat n : Formula).dot = 0 := rfl
end EvalRules

/-- Normalize a local polynomial identity after differentiating along the orbit field.
The named simplifications unfold only the paper's scalar variables. -/
macro "orbit_simp" : tactic => `(tactic|
  simp only [Profile.value, y₄, yH, H, U, V, Formula.wr, sumFlux, ell, p, q, u, z, c, D, x, Q,
    Formula.sq, Formula.a, Formula.b, Formula.α, Formula.β, Formula.P, Formula.e, Formula.F,
    Formula.w, ia, ib, dot_mul, dot_add, dot_sub, dot_neg, dot_nat, dot, velocity,
    eval_mul, eval_add, eval_sub, eval_neg, eval_nat, eval, Profile.state,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, one_mul, mul_one,
    add_zero, zero_add])

namespace Equations
variable {g : Profile} (o : Equations g) {s : ℝ} (hs : 0 < s)

include o hs in
theorem radius_derivative : deriv g.a s = g.a s*g.α s := (o.radius_a s hs).deriv

theorem value_D : g.value D s = g.a s ^ 2 := by orbit_simp; ring
theorem value_x : g.value x s = (g.b s/g.a s)^2 := by orbit_simp; ring_nf
theorem value_yH : g.value yH s = g.value D s - barrier (g.value x s) := by
  unfold barrier; orbit_simp; ring

include o hs

theorem dD : deriv (g.value D) s = 2*g.b s*g.value z s := by
  rw [(o.hasDerivAt D hs).deriv]
  orbit_simp
  field_simp [(o.b_pos s hs).ne']; ring

theorem dx : deriv (g.value x) s = 2 * g.value x s * (g.β s-g.α s) := by
  rw [(o.hasDerivAt x hs).deriv]
  orbit_simp
  ring

theorem derivative_yH : deriv (g.value yH) s = deriv (g.value D) s +
    (4/3 + 16/15*(1-g.value x s))*deriv (g.value x) s := by
  rw [(o.hasDerivAt yH hs).deriv, (o.hasDerivAt D hs).deriv, (o.hasDerivAt x hs).deriv]
  orbit_simp
  ring

theorem dz_at_zero (hz : g.value z s = 0) :
    g.b s * deriv (g.value z) s = 4-2*g.value x s-g.value D s/2 := by
  have ha := (o.a_pos s hs).ne'
  have hb := (o.b_pos s hs).ne'
  have hz' : g.α s = 0 := by
    unfold Profile.value at hz
    change g.α s*(g.a s*g.a s)*(g.b s)⁻¹ = 0 at hz
    simpa [ha,hb] using hz
  rw [(o.hasDerivAt z hs).deriv]
  orbit_simp
  rw [hz']
  field_simp [ha,hb]; ring

theorem derivative_sumFlux : HasDerivAt (g.value sumFlux) (g.w s*(4/g.value D s-1)) s := by
  convert o.hasDerivAt sumFlux hs using 1
  orbit_simp
  field_simp [(o.a_pos s hs).ne']; ring

theorem orbit_sum_relation : g.b s*(g.α s+g.β s) = g.value u s+2*g.value x s*g.value z s := by
  orbit_simp
  field_simp [(o.a_pos s hs).ne', (o.b_pos s hs).ne']; ring

theorem potential_difference : g.value D s*(g.value U s-g.value V s) =
    potentialGap (g.value D s) (g.value x s) (g.value u s) (g.value z s) := by
  unfold potentialGap
  orbit_simp
  field_simp [(o.a_pos s hs).ne', (o.b_pos s hs).ne']; ring

/-- Replacing a scalar formula by its polynomial derivative is valid on a neighborhood
of each positive radius, even for variables requiring regularization at zero. -/
theorem eventually_deriv (h : Formula) :
    deriv (g.value h) =ᶠ[𝓝 s] g.value h.dot := by
  filter_upwards [lt_mem_nhds hs] with t ht using (o.hasDerivAt h ht).deriv

theorem wronskian_jet (wt v y : Formula) : TwoRadius.wronskian (g.value wt) (g.value v)
    (g.value y) =ᶠ[𝓝 s] g.value (Formula.wr wt v y) := by
  filter_upwards [o.eventually_deriv hs v, o.eventually_deriv hs y] with t hv hy
  unfold TwoRadius.wronskian
  rw [hv,hy]
  rfl

theorem firstBarrierFlux : HasDerivAt (TwoRadius.wronskian g.w g.e (g.value y₄))
    (g.w s*g.e s*(4*(1-g.value x s + (deriv g.a s)^2))) s := by
  apply HasDerivAt.congr_of_eventuallyEq _ (o.wronskian_jet hs w e y₄)
  convert o.hasDerivAt (Formula.wr w e y₄) hs using 1
  rw [o.radius_derivative hs]
  orbit_simp
  field_simp [(o.a_pos s hs).ne']; ring

theorem secondBarrierFlux : HasDerivAt (TwoRadius.wronskian g.w g.e (g.value yH))
    (g.w s*g.e s*barrierSource (g.value D s) (g.value x s) (g.value u s) (deriv g.a s)) s := by
  apply HasDerivAt.congr_of_eventuallyEq _ (o.wronskian_jet hs w e yH)
  convert o.hasDerivAt (Formula.wr w e yH) hs using 1
  rw [o.radius_derivative hs]
  unfold barrierSource
  orbit_simp
  field_simp [(o.a_pos s hs).ne']; ring

omit hs

theorem sturmEquation (h pot : Formula)
    (identity : ∀ t, 0 < t → g.value (ell*h.dot).dot t =
      -(g.value ell t*g.value pot t*g.value h t)) :
    Solves (g.value ell) (g.value pot) (g.value h) where
  diff t ht := (o.hasDerivAt h ht).differentiableAt
  flux t ht := by
    rw [← identity t ht]
    apply (o.hasDerivAt (ell*h.dot) ht).congr_of_eventuallyEq
    filter_upwards [o.eventually_deriv ht h] with t' hd
    rw [hd]; rfl

set_option maxHeartbeats 1200000 in
theorem comparisonEquation : Solves (g.value ell) (g.value U) (g.value p) := by
  apply o.sturmEquation p U
  intro t ht
  orbit_simp
  rw [o.drift t ht]
  field_simp [(o.a_pos t ht).ne', (o.b_pos t ht).ne']; ring

set_option maxHeartbeats 1200000 in
theorem nodalEquation : Solves (g.value ell) (g.value V) (g.value q) := by
  apply o.sturmEquation q V
  intro t ht
  orbit_simp
  rw [o.drift t ht]
  field_simp [(o.a_pos t ht).ne', (o.b_pos t ht).ne']; ring

end Equations
end TwoRadius.Orbit
