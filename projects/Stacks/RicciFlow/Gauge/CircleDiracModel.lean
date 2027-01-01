/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination

/-! # The twisted Dirac operator on the circle

Source: Differential Geometry Stacks Project, *Gauge theory*, Dirac index, heat page
(`gauge-theory/dirac-index/heat.html`, items `#circle-example`, `#four-values`,
`#semicircle-minimum` and `#circle-limits`).

On the circle with coordinate `x`, a real function `f` twists differentiation. The two
halves of the Dirac operator are
`D⁺u = u′ + f′u` (`diracPlus`) and `D⁻v = −v′ + f′v` (`diracMinus`).
Here everything is real valued; a complex function splits into its real and imaginary
parts, and every identity below is linear in `u` and `v`.

What this file proves, about functions `ℝ → ℝ` (periodicity is not used except where
stated):

* Kernels. For differentiable `f`, `u`, `v` on `ℝ`, `(e^f u)′ = e^f D⁺u` and
  `(e^{−f} v)′ = −e^{−f} D⁻v`. Hence `D⁺e^{−f} = 0`, `D⁻e^{f} = 0`, and every differentiable
  solution of `D⁺u = 0` on all of `ℝ` is the multiple `u(0) e^{f(0)} e^{−f}` (and every
  differentiable solution of `D⁻v = 0` is `v(0) e^{−f(0)} e^{f}`). Differentiability is
  needed: Lean's `deriv` is zero at a point of non-differentiability, so with `f = 0` and `u`
  the indicator of `{0}` the defined `D⁺u` vanishes everywhere although `u(1) ≠ u(0)`.
  So each kernel is spanned by one function; the page concludes that the index is zero.
* Products. `D⁻D⁺u = −u″ + ((f′)² − f″) u` and `D⁺D⁻v = −v″ + ((f′)² + f″) v`, pointwise,
  assuming `u`, `u′` and `f′` are differentiable at the point.
* The example `f = a cos x`. Then `f′ = −a sin x`, `f″ = −a cos x`, and the two potentials
  are `V₊ = (f′)² − f″ = a² sin² x + a cos x` (`potentialPlus`) and
  `V₋ = (f′)² + f″ = a² sin² x − a cos x` (`potentialMinus`). The reflection
  `Rx = π − x` swaps them and preserves the second derivative; it fixes `π/2` and sends
  `−π/2` to `−π/2 + 2π`, so it fixes both ends of the semicircle `I = (−π/2, π/2)` on the
  circle. `V₊ − V₋ = 2a cos x`, which is `≥ 0` on the closed semicircle when `a ≥ 0`.
  If `u` solves `(∂ₜ − ∂ₓ² + V₋)u = 0` at `x` and at `Rx`, then
  `v = u(t,x) − u(t,Rx)` satisfies `(∂ₜ − ∂ₓ² + V₋)v = 2a cos x · u(t,Rx)` at `x`; this
  is proved here as a pointwise identity between the jets.
* Half turn. `e^{f(x+π)} = e^{−f(x)}`, and the normalized densities
  `ρ±(x) = e^{∓2a cos x} / Z(a)`, with `Z(a) = ∫₀^{2π} e^{2a cos x} dx > 0`, satisfy
  `ρ₊(x + π) = ρ₋(x)` and both have integral one over `[0, 2π]`.
* Minimum principle, pointwise step. If `c + V > 0`, `vₜ ≤ 0`, `vₓₓ ≥ 0` and `v < 0`,
  then `vₜ − vₓₓ + (V + c)v < 0`; and `w = e^{−ct}v` satisfies
  `∂ₜw − ∂ₓ²w + (V + c)w = e^{−ct}(∂ₜv − ∂ₓ²v + Vv)`.

Not proved here: the heat kernels, their eigenfunction expansions, the existence and
positivity of solutions, the minimum principle itself on `[0, T] × Ī`, the kernel
comparison `K₊(t,x,y) = K₋(t,Rx,Ry)` and the small-time expansions. The file supplies the
explicit calculations those arguments use.
-/

namespace RicciFlow.Gauge.CircleDiracModel

/-- The positive half of the twisted Dirac operator on the circle, `D⁺u = u′ + f′u`,
evaluated at `x`. Derivatives are Mathlib's `deriv` (zero where a function is not
differentiable); the theorems below assume differentiability where it matters. -/
noncomputable def diracPlus (f u : ℝ → ℝ) (x : ℝ) : ℝ := deriv u x + deriv f x * u x

/-- The negative half of the twisted Dirac operator on the circle, `D⁻v = −v′ + f′v`,
evaluated at `x`. It is the formal adjoint of `D⁺` for periodic functions (integration by
parts; not proved here). -/
noncomputable def diracMinus (f v : ℝ → ℝ) (x : ℝ) : ℝ := -deriv v x + deriv f x * v x

/-- The potential `V₊(x) = a² sin² x + a cos x`. For `f = a cos x` it equals `(f′)² − f″`
(`cos_potentials`), the potential of `D⁻D⁺ = −∂² + V₊`. -/
noncomputable def potentialPlus (a x : ℝ) : ℝ := a ^ 2 * Real.sin x ^ 2 + a * Real.cos x

/-- The potential `V₋(x) = a² sin² x − a cos x`. For `f = a cos x` it equals `(f′)² + f″`
(`cos_potentials`), the potential of `D⁺D⁻ = −∂² + V₋`. -/
noncomputable def potentialMinus (a x : ℝ) : ℝ := a ^ 2 * Real.sin x ^ 2 - a * Real.cos x

/-- The normalizing constant `Z(a) = ∫₀^{2π} e^{2a cos x} dx`, the squared `L²` length of
the kernel element `e^{f}` for `f = a cos x`. It is positive (`normConst_pos`) and equals
`∫₀^{2π} e^{−2a cos x} dx` (`integral_exp_neg_eq_normConst`). -/
noncomputable def normConst (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..2 * Real.pi, Real.exp (2 * a * Real.cos x)

/-- The density `ρ₊(x) = e^{−2a cos x} / Z(a)`: the squared normalized kernel element
`e^{−f}` of `D⁺` for `f = a cos x`. -/
noncomputable def rhoPlus (a x : ℝ) : ℝ := Real.exp (-(2 * a * Real.cos x)) / normConst a

/-- The density `ρ₋(x) = e^{2a cos x} / Z(a)`: the squared normalized kernel element
`e^{f}` of `D⁻` for `f = a cos x`. -/
noncomputable def rhoMinus (a x : ℝ) : ℝ := Real.exp (2 * a * Real.cos x) / normConst a

/-! ## Kernels -/

/-- Integrating factor for `D⁺`: `(e^f u)′ = e^f (u′ + f′u) = e^f D⁺u` at `x`, when `f`
and `u` are differentiable at `x` (both are used, for the product and chain rules). -/
theorem deriv_exp_mul {f u : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hu : DifferentiableAt ℝ u x) :
    deriv (fun y => Real.exp (f y) * u y) x = Real.exp (f x) * diracPlus f u x := by
  have h : HasDerivAt (fun y => Real.exp (f y) * u y)
      (Real.exp (f x) * deriv f x * u x + Real.exp (f x) * deriv u x) x :=
    hf.hasDerivAt.exp.mul hu.hasDerivAt
  rw [h.deriv, diracPlus]
  ring

/-- Integrating factor for `D⁻`: `(e^{−f} v)′ = e^{−f}(v′ − f′v) = −e^{−f} D⁻v` at `x`,
when `f` and `v` are differentiable at `x`. -/
theorem deriv_exp_neg_mul {f v : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ v x) :
    deriv (fun y => Real.exp (-f y) * v y) x = -(Real.exp (-f x) * diracMinus f v x) := by
  have h : HasDerivAt (fun y => Real.exp (-f y) * v y)
      (Real.exp (-f x) * -deriv f x * v x + Real.exp (-f x) * deriv v x) x :=
    hf.hasDerivAt.neg.exp.mul hv.hasDerivAt
  rw [h.deriv, diracMinus]
  ring

/-- `e^{−f}` lies in the kernel of `D⁺`: `(e^{−f})′ + f′e^{−f} = −f′e^{−f} + f′e^{−f} = 0`
at every point where `f` is differentiable. -/
theorem diracPlus_exp_neg {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    diracPlus f (fun y => Real.exp (-f y)) x = 0 := by
  have h : HasDerivAt (fun y => Real.exp (-f y)) (Real.exp (-f x) * -deriv f x) x :=
    hf.hasDerivAt.neg.exp
  rw [diracPlus, h.deriv]
  ring

/-- `e^{f}` lies in the kernel of `D⁻`: `−(e^{f})′ + f′e^{f} = −f′e^{f} + f′e^{f} = 0`
at every point where `f` is differentiable. -/
theorem diracMinus_exp {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    diracMinus f (fun y => Real.exp (f y)) x = 0 := by
  rw [diracMinus, hf.hasDerivAt.exp.deriv]
  ring

/-- The kernel of `D⁺` on `ℝ` is one dimensional. If `f` and `u` are differentiable and
`D⁺u = 0` everywhere, then `(e^f u)′ = 0` (`deriv_exp_mul`), so `e^f u` is the constant
`e^{f(0)} u(0)` and `u = u(0) e^{f(0)} e^{−f}`. -/
theorem eq_of_diracPlus_eq_zero {f u : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hu : Differentiable ℝ u) (h : ∀ x, diracPlus f u x = 0) (x : ℝ) :
    u x = u 0 * Real.exp (f 0) * Real.exp (-f x) := by
  have hg : Differentiable ℝ (fun y => Real.exp (f y) * u y) := fun y =>
    ((hf y).hasDerivAt.exp.mul (hu y).hasDerivAt).differentiableAt
  have h0 : ∀ y, deriv (fun y => Real.exp (f y) * u y) y = 0 := fun y => by
    rw [deriv_exp_mul (hf y) (hu y), h y, mul_zero]
  have hc : Real.exp (f x) * u x = Real.exp (f 0) * u 0 :=
    is_const_of_deriv_eq_zero hg h0 x 0
  calc u x = Real.exp (-f x) * (Real.exp (f x) * u x) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = u 0 * Real.exp (f 0) * Real.exp (-f x) := by rw [hc]; ring

/-- The kernel of `D⁻` on `ℝ` is one dimensional. If `f` and `v` are differentiable and
`D⁻v = 0` everywhere, then `(e^{−f} v)′ = 0` (`deriv_exp_neg_mul`), so
`v = v(0) e^{−f(0)} e^{f}`. -/
theorem eq_of_diracMinus_eq_zero {f v : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hv : Differentiable ℝ v) (h : ∀ x, diracMinus f v x = 0) (x : ℝ) :
    v x = v 0 * Real.exp (-f 0) * Real.exp (f x) := by
  have hg : Differentiable ℝ (fun y => Real.exp (-f y) * v y) := fun y =>
    ((hf y).hasDerivAt.neg.exp.mul (hv y).hasDerivAt).differentiableAt
  have h0 : ∀ y, deriv (fun y => Real.exp (-f y) * v y) y = 0 := fun y => by
    rw [deriv_exp_neg_mul (hf y) (hv y), h y, mul_zero, neg_zero]
  have hc : Real.exp (-f x) * v x = Real.exp (-f 0) * v 0 :=
    is_const_of_deriv_eq_zero hg h0 x 0
  calc v x = Real.exp (f x) * (Real.exp (-f x) * v x) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = v 0 * Real.exp (-f 0) * Real.exp (f x) := by rw [hc]; ring

/-! ## The two products -/

/-- `D⁻D⁺u = −(u′ + f′u)′ + f′(u′ + f′u) = −u″ + ((f′)² − f″)u` at `x`. The hypotheses
that `u`, `u′` and `f′` are differentiable at `x` justify differentiating `D⁺u` there;
the terms `∓f′u′` cancel. -/
theorem diracMinus_diracPlus {f u : ℝ → ℝ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hu' : DifferentiableAt ℝ (deriv u) x) (hf' : DifferentiableAt ℝ (deriv f) x) :
    diracMinus f (diracPlus f u) x =
      -deriv (deriv u) x + (deriv f x ^ 2 - deriv (deriv f) x) * u x := by
  have hD : HasDerivAt (diracPlus f u)
      (deriv (deriv u) x + (deriv (deriv f) x * u x + deriv f x * deriv u x)) x :=
    hu'.hasDerivAt.add (hf'.hasDerivAt.mul hu.hasDerivAt)
  rw [diracMinus, hD.deriv, diracPlus]
  ring

/-- `D⁺D⁻v = (−v′ + f′v)′ + f′(−v′ + f′v) = −v″ + ((f′)² + f″)v` at `x`, when `v`, `v′`
and `f′` are differentiable at `x`. The sign of `f″` is the opposite of the one in
`diracMinus_diracPlus`. -/
theorem diracPlus_diracMinus {f v : ℝ → ℝ} {x : ℝ} (hv : DifferentiableAt ℝ v x)
    (hv' : DifferentiableAt ℝ (deriv v) x) (hf' : DifferentiableAt ℝ (deriv f) x) :
    diracPlus f (diracMinus f v) x =
      -deriv (deriv v) x + (deriv f x ^ 2 + deriv (deriv f) x) * v x := by
  have hD : HasDerivAt (diracMinus f v)
      (-deriv (deriv v) x + (deriv (deriv f) x * v x + deriv f x * deriv v x)) x :=
    hv'.hasDerivAt.neg.add (hf'.hasDerivAt.mul hv.hasDerivAt)
  rw [diracPlus, hD.deriv, diracMinus]
  ring

/-! ## The example `f = a cos x` -/

/-- For `f = a cos x`, the derivative is `f′ = −a sin x`. -/
theorem deriv_a_cos (a : ℝ) :
    deriv (fun y => a * Real.cos y) = fun y => -(a * Real.sin y) := by
  funext y
  rw [((Real.hasDerivAt_cos y).const_mul a).deriv, mul_neg]

/-- For `f = a cos x`, the second derivative is `f″ = −a cos x`. -/
theorem deriv_deriv_a_cos (a x : ℝ) :
    deriv (deriv (fun y => a * Real.cos y)) x = -(a * Real.cos x) := by
  have h : HasDerivAt (fun y => -(a * Real.sin y)) (-(a * Real.cos x)) x :=
    ((Real.hasDerivAt_sin x).const_mul a).neg
  rw [deriv_a_cos, h.deriv]

/-- For `f = a cos x`: `(f′)² − f″ = a² sin² x + a cos x = V₊` and
`(f′)² + f″ = a² sin² x − a cos x = V₋`. These are the potentials of `D⁻D⁺` and `D⁺D⁻`. -/
theorem cos_potentials (a x : ℝ) :
    deriv (fun y => a * Real.cos y) x ^ 2 - deriv (deriv (fun y => a * Real.cos y)) x =
        potentialPlus a x ∧
      deriv (fun y => a * Real.cos y) x ^ 2 + deriv (deriv (fun y => a * Real.cos y)) x =
        potentialMinus a x := by
  rw [deriv_deriv_a_cos, deriv_a_cos, potentialPlus, potentialMinus]
  constructor <;> ring

/-- For `f = a cos x`, `D⁻D⁺ = −∂² + V₊`: `D⁻D⁺u = −u″ + V₊u` at `x` when `u` and `u′` are
differentiable at `x` (the derivative of `f′ = −a sin x` exists everywhere). -/
theorem diracMinus_diracPlus_cos {u : ℝ → ℝ} {a x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hu' : DifferentiableAt ℝ (deriv u) x) :
    diracMinus (fun y => a * Real.cos y) (diracPlus (fun y => a * Real.cos y) u) x =
      -deriv (deriv u) x + potentialPlus a x * u x := by
  have hf' : DifferentiableAt ℝ (deriv fun y => a * Real.cos y) x := by
    rw [deriv_a_cos]
    exact ((Real.hasDerivAt_sin x).const_mul a).neg.differentiableAt
  rw [diracMinus_diracPlus hu hu' hf', (cos_potentials a x).1]

/-- For `f = a cos x`, `D⁺D⁻ = −∂² + V₋`: `D⁺D⁻v = −v″ + V₋v` at `x` when `v` and `v′` are
differentiable at `x`. -/
theorem diracPlus_diracMinus_cos {v : ℝ → ℝ} {a x : ℝ} (hv : DifferentiableAt ℝ v x)
    (hv' : DifferentiableAt ℝ (deriv v) x) :
    diracPlus (fun y => a * Real.cos y) (diracMinus (fun y => a * Real.cos y) v) x =
      -deriv (deriv v) x + potentialMinus a x * v x := by
  have hf' : DifferentiableAt ℝ (deriv fun y => a * Real.cos y) x := by
    rw [deriv_a_cos]
    exact ((Real.hasDerivAt_sin x).const_mul a).neg.differentiableAt
  rw [diracPlus_diracMinus hv hv' hf', (cos_potentials a x).2]

/-- The reflection `Rx = π − x` interchanges the potentials, since `sin(π − x) = sin x`
and `cos(π − x) = −cos x`: `V₊(Rx) = V₋(x)` and `V₋(Rx) = V₊(x)`. It fixes `π/2`, and it
sends `−π/2` to `3π/2 = −π/2 + 2π`, the same point of the circle. -/
theorem reflect (a x : ℝ) :
    potentialPlus a (Real.pi - x) = potentialMinus a x ∧
      potentialMinus a (Real.pi - x) = potentialPlus a x ∧
      Real.pi - Real.pi / 2 = Real.pi / 2 ∧
      Real.pi - -(Real.pi / 2) = -(Real.pi / 2) + 2 * Real.pi := by
  simp only [potentialPlus, potentialMinus, Real.sin_pi_sub, Real.cos_pi_sub]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The reflection preserves the second derivative: for any `g : ℝ → ℝ`,
`(g ∘ R)″(x) = g″(Rx)` with `Rx = π − x` (two sign changes; no differentiability is needed
because Mathlib's `deriv` is compatible with affine reparametrization). -/
theorem deriv_deriv_reflect (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y => g (Real.pi - y))) x = deriv (deriv g) (Real.pi - x) := by
  have h1 : deriv (fun y => g (Real.pi - y)) = fun y => -deriv g (Real.pi - y) :=
    funext fun y => deriv_comp_const_sub g Real.pi y
  rw [h1, deriv.fun_neg, deriv_comp_const_sub (deriv g) Real.pi x, neg_neg]

/-- The difference of the two potentials is `V₊ − V₋ = 2a cos x`. -/
theorem potentialPlus_sub_potentialMinus (a x : ℝ) :
    potentialPlus a x - potentialMinus a x = 2 * a * Real.cos x := by
  rw [potentialPlus, potentialMinus]
  ring

/-- On the closed semicircle `−π/2 ≤ x ≤ π/2`, `cos x ≥ 0`, so `V₊ − V₋ = 2a cos x ≥ 0`
when `a ≥ 0`. Both hypotheses are used in the proof. Outside the semicircle the sign fails
(the case `a = 1`, `x = 2` is checked in `checks/CircleDiracModelChecks.lean`; the case
`a < 0` is not treated here). -/
theorem potentialPlus_sub_potentialMinus_nonneg {a x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ potentialPlus a x - potentialMinus a x := by
  rw [potentialPlus_sub_potentialMinus]
  exact mul_nonneg (by linarith) (Real.cos_nonneg_of_mem_Icc hx)

/-- The equation for the reflected difference, as a pointwise identity between jets. Let
`u, uₜ, uₓₓ` be the values of a solution and its derivatives at `(t, x)`, and `r, rₜ, rₓₓ`
those of `u(t, R·)` at `(t, x)`. If `u` solves `(∂ₜ − ∂ₓ² + V₋)u = 0` at `x`, and the
reflected function solves the reflected equation `rₜ − rₓₓ + V₋(Rx) r = 0`
(by `deriv_deriv_reflect`), then the difference `u − r` satisfies
`(∂ₜ − ∂ₓ² + V₋)(u − r) = (V₊ − V₋) r = 2a cos x · r`, using `V₋(Rx) = V₊(x)`. -/
theorem reflected_difference {a x ut uxx rt rxx u r : ℝ}
    (hu : ut - uxx + potentialMinus a x * u = 0)
    (hr : rt - rxx + potentialMinus a (Real.pi - x) * r = 0) :
    ut - rt - (uxx - rxx) + potentialMinus a x * (u - r) = 2 * a * Real.cos x * r := by
  linear_combination hu - hr + r * potentialPlus_sub_potentialMinus a x +
    r * (reflect a x).2.1

/-! ## The half turn and the two densities -/

/-- Half turn: `e^{f(x+π)} = e^{−f(x)}` for `f = a cos x`, since `cos(x + π) = −cos x`.
So the kernel elements `e^{f}` and `e^{−f}` are translates by half a turn. -/
theorem exp_half_turn (a x : ℝ) :
    Real.exp (a * Real.cos (x + Real.pi)) = Real.exp (-(a * Real.cos x)) := by
  rw [Real.cos_add_pi, mul_neg]

/-- The densities are translates by half a turn: `ρ₊(x + π) = ρ₋(x)`. -/
theorem rhoPlus_half_turn (a x : ℝ) : rhoPlus a (x + Real.pi) = rhoMinus a x := by
  simp only [rhoPlus, rhoMinus, Real.cos_add_pi, mul_neg, neg_neg]

/-- The normalizing constant `Z(a) = ∫₀^{2π} e^{2a cos x} dx` is positive: the integrand
is continuous and positive and `0 < 2π`. -/
theorem normConst_pos (a : ℝ) : 0 < normConst a := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x _ => Real.exp_pos _) ?_
  · exact (by fun_prop : Continuous fun x => Real.exp (2 * a * Real.cos x)).intervalIntegrable _ _
  · positivity

/-- `∫₀^{2π} e^{−2a cos x} dx = Z(a)`. Substitute `x ↦ x + π` (so `−cos x = cos(x + π)`),
then use `2π`-periodicity of `e^{2a cos x}` to move `[π, 3π]` back to `[0, 2π]`. -/
theorem integral_exp_neg_eq_normConst (a : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.exp (-(2 * a * Real.cos x))) = normConst a := by
  have hper : Function.Periodic (fun x => Real.exp (2 * a * Real.cos x)) (2 * Real.pi) :=
    fun x => by simp only [Real.cos_add_two_pi]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x => Real.exp (2 * a * Real.cos x)) Real.pi (a := 0) (b := 2 * Real.pi)
  simp only [Real.cos_add_pi, mul_neg] at hshift
  rw [hshift, zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq Real.pi 0, zero_add, normConst]

/-- Both normalized densities `ρ± = e^{∓2a cos x}/Z(a)` have integral one over `[0, 2π]`,
for every real `a`. -/
theorem integral_rho (a : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, rhoPlus a x) = 1 ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, rhoMinus a x) = 1 := by
  simp only [rhoPlus, rhoMinus, intervalIntegral.integral_div, integral_exp_neg_eq_normConst]
  exact ⟨div_self (normConst_pos a).ne', div_self (normConst_pos a).ne'⟩

/-! ## The minimum principle -/

/-- The pointwise contradiction at a negative minimum. Read `vt, vxx, v` as `∂ₜv, ∂ₓ²v, v`
at a minimum point at a positive time, `V` as the potential there and `c` as the shift.
If `V + c > 0`, `vₜ ≤ 0`, `vₓₓ ≥ 0` and `v < 0`, then `vₜ − vₓₓ + (V + c)v < 0`; the
potential term is strictly negative because `V + c > 0` and `v < 0`. So
`(∂ₜ − ∂ₓ² + V + c)v ≥ 0` fails there. -/
theorem neg_min_contra {vt vxx V v c : ℝ} (hcV : 0 < V + c) (ht : vt ≤ 0) (hxx : 0 ≤ vxx)
    (hv : v < 0) : vt - vxx + (V + c) * v < 0 := by
  nlinarith [mul_neg_of_pos_of_neg hcV hv]

/-- The shift by `e^{−ct}`. With `w(t, x) = e^{−ct} v(t, x)`,
`∂ₜw − ∂ₓ²w + (V + c)w = e^{−ct}(∂ₜv − ∂ₓ²v + Vv)` at `(t, x)`. The hypothesis is that
`s ↦ v(s, x)` is differentiable at `t` (for the product rule in time); the space
derivatives of `e^{−ct}v(t, ·)` are `e^{−ct}` times those of `v(t, ·)` with no hypothesis,
because the factor is constant in `x`. -/
theorem shift_identity {v : ℝ → ℝ → ℝ} {c V t x : ℝ}
    (hvt : DifferentiableAt ℝ (fun s => v s x) t) :
    deriv (fun s => Real.exp (-c * s) * v s x) t -
        deriv (deriv (fun y => Real.exp (-c * t) * v t y)) x +
        (V + c) * (Real.exp (-c * t) * v t x) =
      Real.exp (-c * t) * (deriv (fun s => v s x) t - deriv (deriv (v t)) x + V * v t x) := by
  have h0 : HasDerivAt (fun s => -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h : HasDerivAt (fun s => Real.exp (-c * s) * v s x)
      (Real.exp (-c * t) * -c * v t x + Real.exp (-c * t) * deriv (fun s => v s x) t) t :=
    h0.exp.mul hvt.hasDerivAt
  rw [h.deriv, deriv_const_mul_field', deriv_const_mul_field]
  ring

end RicciFlow.Gauge.CircleDiracModel
