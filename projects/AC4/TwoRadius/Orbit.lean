import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! The normalized first-order orbit equations on the *open* principal interval.
Two auxiliary reciprocal coordinates keep the repeated differentiations polynomial.
The derivative checker below is just the ordinary one-variable product rule. -/

open Set Filter Topology

namespace TwoRadius.Orbit

inductive Coord | a | b | α | β | P | e | F | w | ia | ib
  deriving DecidableEq

/-- A formula in the orbit variables. Constants are real, so rational factors have
their usual meaning. No inversions of functions are built into this calculus. -/
inductive Formula
  | var (i : Coord) | const (r : ℝ)
  | add (u v : Formula) | mul (u v : Formula) | neg (u : Formula)

namespace Formula

instance : Add Formula := ⟨add⟩
instance : Mul Formula := ⟨mul⟩
instance : Neg Formula := ⟨neg⟩
instance : Sub Formula := ⟨fun p q => add p (neg q)⟩
instance (n : Nat) : OfNat Formula n := ⟨const n⟩
abbrev sq (p : Formula) : Formula := p*p

/-- Evaluation at a state. -/
def eval (X : Coord → ℝ) : Formula → ℝ
  | var i => X i
  | const r => r
  | add u v => eval X u + eval X v
  | mul u v => eval X u * eval X v
  | neg u => - eval X u

abbrev a := var .a
abbrev b := var .b
abbrev α := var .α
abbrev β := var .β
abbrev P := var .P
abbrev e := var .e
abbrev F := var .F
abbrev w := var .w
abbrev ia := var .ia
abbrev ib := var .ib
abbrev D := sq a
abbrev Q := b*ia
abbrev x := sq Q
abbrev c := b*sq ia
abbrev z := α*D*ib
abbrev u := b*(β-α)
abbrev ell := w*sq c
abbrev p := e*D*ib
abbrev q := z+1

/-- e=f-2 and F=f'. P=f'-2α-β. The two tangential Ricci equations,
the radial Ricci equation, and the trace equation determine these derivatives. -/
noncomputable def velocity : Coord → Formula
  | .a => a*α
  | .b => b*β
  | .α => P*α + 4*sq ia - 2*sq c - const (1/2)
  | .β => P*β + 2*sq c - const (1/2)
  | .P => const (1/2) + 2*sq α + sq β
  | .e => F
  | .F => P*F-e
  | .w => -(P*w)
  | .ia => -(ia*α)
  | .ib => -(ib*β)

/-- Directional derivative along the orbit system. -/
noncomputable def dot : Formula → Formula
  | var i => velocity i
  | const _ => 0
  | add u v => dot u + dot v
  | mul u v => dot u*v + u*dot v
  | neg u => -(dot u)

end Formula

/-- Ordinary scalar functions of arclength. We store the logarithmic rates and
the shifted potential to avoid differentiating quotients at the singular orbit. -/
structure Profile where
  a : ℝ → ℝ
  b : ℝ → ℝ
  α : ℝ → ℝ
  β : ℝ → ℝ
  P : ℝ → ℝ
  e : ℝ → ℝ
  F : ℝ → ℝ
  w : ℝ → ℝ

noncomputable def Profile.state (g : Profile) (s : ℝ) : Coord → ℝ
  | .a => g.a s | .b => g.b s | .α => g.α s | .β => g.β s
  | .P => g.P s | .e => g.e s | .F => g.F s | .w => g.w s
  | .ia => (g.a s)⁻¹ | .ib => (g.b s)⁻¹

noncomputable def Profile.value (g : Profile) (h : Formula) (s : ℝ) : ℝ :=
  h.eval (g.state s)

/-- Primitive first-order equations. All derivatives and divisions here concern
s>0. The Gaussian radial weight may have any positive normalization. -/
structure Equations (g : Profile) : Prop where
  a_pos : ∀ s, 0 < s → 0 < g.a s
  b_pos : ∀ s, 0 < s → 0 < g.b s
  w_pos : ∀ s, 0 < s → 0 < g.w s
  drift : ∀ s, 0 < s → g.P s = g.F s - 2*g.α s - g.β s
  radius_a : ∀ s, 0 < s → HasDerivAt g.a (g.a s*g.α s) s
  radius_b : ∀ s, 0 < s → HasDerivAt g.b (g.b s*g.β s) s
  horizontal : ∀ s, 0 < s → HasDerivAt g.α (g.value (Formula.velocity .α) s) s
  vertical : ∀ s, 0 < s → HasDerivAt g.β (g.value (Formula.velocity .β) s) s
  radial : ∀ s, 0 < s → HasDerivAt g.P (g.value (Formula.velocity .P) s) s
  potential : ∀ s, 0 < s → HasDerivAt g.e (g.F s) s
  trace : ∀ s, 0 < s → HasDerivAt g.F (g.P s*g.F s-g.e s) s
  weight : ∀ s, 0 < s → HasDerivAt g.w (-(g.P s*g.w s)) s

theorem Equations.hasDerivAt {g : Profile} (o : Equations g) (h : Formula) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (g.value h) (g.value h.dot s) s := by
  induction h with
  | var i =>
    cases i with
    | a => exact o.radius_a s hs
    | b => exact o.radius_b s hs
    | α => exact o.horizontal s hs
    | β => exact o.vertical s hs
    | P => exact o.radial s hs
    | e => exact o.potential s hs
    | F => exact o.trace s hs
    | w => exact o.weight s hs
    | ia =>
      change HasDerivAt (fun t => (g.a t)⁻¹) (-((g.a s)⁻¹ * g.α s)) s
      convert (o.radius_a s hs).fun_inv (o.a_pos s hs).ne' using 1
      field_simp [(o.a_pos s hs).ne']
    | ib =>
      change HasDerivAt (fun t => (g.b t)⁻¹) (-((g.b s)⁻¹ * g.β s)) s
      convert (o.radius_b s hs).fun_inv (o.b_pos s hs).ne' using 1
      field_simp [(o.b_pos s hs).ne']
  | const r =>
    change HasDerivAt (fun _ : ℝ => r) ((0 : ℕ) : ℝ) s
    simpa using hasDerivAt_const s r
  | add u v hu hv =>
    change HasDerivAt (fun t => g.value u t + g.value v t) (g.value u.dot s + g.value v.dot s) s
    exact HasDerivAt.add hu hv
  | mul u v hu hv =>
    change HasDerivAt (fun t => g.value u t * g.value v t)
      (g.value u.dot s * g.value v s + g.value u s * g.value v.dot s) s
    exact HasDerivAt.mul hu hv
  | neg u hu =>
    change HasDerivAt (fun t => -g.value u t) (-(g.value u.dot s)) s
    exact HasDerivAt.neg hu

/-- A weighted Wronskian written without taking the derivative of an extension at zero. -/
noncomputable def Formula.wr (m p q : Formula) : Formula := p*(m*q.dot)-q*(m*p.dot)

end TwoRadius.Orbit
