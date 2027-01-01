/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.ChristoffelKoszul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.VectorField

/-! # The coordinate Levi-Civita connection on a chart

Source: DG Stacks, `metric-and-connection/#christoffel-formula`, `#koszul-formula` and
`connections-in-frames/#christoffel-smoothness` (ricciflow.org).

Let `E` be a finite-dimensional real normed space (the model of a chart), `U ⊆ E` open, and
`g : E → (E →L[ℝ] E →L[ℝ] ℝ)` a metric in coordinates: `g(y)` is a symmetric bilinear form for
every `y ∈ U`, positive definite at the point `x` where we work. A vector field on the chart is a
map `X : E → E`. For symbols `Γ(y)(v,w) ∈ E` the coordinate connection is
`(∇_X Y)(x) = DY(x)(X(x)) + Γ(x)(X(x), Y(x))`, in indices `∇_i Y^k = ∂_i Y^k + Γ_{ij}^k Y^j`.
Take for `Γ` the Christoffel symbols `christoffel g` of `ChristoffelKoszul`, defined by
`2 g(Γ(v,w), z) = Dg(v)(w,z) + Dg(w)(v,z) − Dg(z)(v,w)`. We prove, at `x`:

* `torsionFree`: `∇_X Y − ∇_Y X = [X, Y]`, the Lie bracket `DY(X) − DX(Y)` of Mathlib's
  `VectorField.lieBracket`; this uses only the symmetry `Γ(v,w) = Γ(w,v)`.
* `metricCompat`: `X(g(Y,Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)` when `g`, `Y`, `Z` are
  differentiable at `x`;
* `leibniz`: `∇_X (f Y) = (Xf) Y + f ∇_X Y`;
* `unique`: if other symbols `Γ'` give a connection that is torsion-free and compatible with `g`
  at `x`, then `Γ'(x) = Γ(x)`. Constant fields `v`, `w`, `z` suffice for this.

Not done here: identifying `∇` with Mathlib's `CovariantDerivative.leviCivitaConnection`. That
needs `g` as a `RiemannianBundle` structure on the tangent bundle of the chart, and Mathlib's
Levi-Civita API is stated for such a bundle on a whole manifold.
-/

namespace RicciFlow.Geometry.Metric.CoordinateLeviCivita

open RicciFlow.Geometry.ChristoffelKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate connection with symbols `Γ`: `(∇_X Y)(x) = DY(x)(X(x)) + Γ(x)(X(x), Y(x))`,
in indices `∂_i Y^k + Γ_{ij}^k Y^j` with `X = ∂_i`. Here `DY(x)` is the Fréchet derivative of
`Y` at `x` (zero if `Y` is not differentiable there). -/
noncomputable def coordCov (Γ : E → E → E → E) (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) + Γ x (X x) (Y x)

/-- **Torsion-freeness.** If `g` is symmetric on an open set `U ∋ x`, the coordinate connection of
the Christoffel symbols satisfies `∇_X Y − ∇_Y X = [X, Y]` at `x`. The `Γ` terms cancel by
`christoffel_symm`; what remains is the Lie bracket `DY(X) − DX(Y)`. -/
theorem torsionFree (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (hsymm : ∀ y ∈ U, ∀ a b : E, g y a b = g y b a) (X Y : E → E) :
    coordCov (christoffel g) X Y x - coordCov (christoffel g) Y X x =
      VectorField.lieBracket ℝ X Y x := by
  rw [coordCov, coordCov, VectorField.lieBracket, christoffel_symm g U hU x hx hsymm (X x)]
  abel

/-- The derivative of `y ↦ g(y)(Y(y), Z(y))` in the direction `v`, by the product rule:
`Dg(v)(Y, Z) + g(DY(v), Z) + g(Y, DZ(v))`. -/
theorem fderiv_metric_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (hg : DifferentiableAt ℝ g x)
    (Y Z : E → E) (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) (v : E) :
    fderiv ℝ (fun y => g y (Y y) (Z y)) x v =
      fderiv ℝ g x v (Y x) (Z x) + g x (fderiv ℝ Y x v) (Z x) + g x (Y x) (fderiv ℝ Z x v) := by
  have h1 : DifferentiableAt ℝ (fun y => g y (Y y)) x := hg.clm_apply hY
  rw [fderiv_clm_apply h1 hZ, fderiv_clm_apply hg hY]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

/-- **Metric compatibility.** Let `g` be symmetric on an open set `U ∋ x`, positive definite and
differentiable at `x`, and let `Y`, `Z` be differentiable at `x`. Then
`X(g(Y,Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)` at `x`. The product rule produces
`Dg(X)(Y,Z) + g(DY(X), Z) + g(Y, DZ(X))`, and `christoffel_metric_compat` rewrites the first term
as `g(Γ(X,Y), Z) + g(Y, Γ(X,Z))`. -/
theorem metricCompat [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (hU : IsOpen U) (x : E) (hx : x ∈ U) (hsymm : ∀ y ∈ U, ∀ a b : E, g y a b = g y b a)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v) (hg : DifferentiableAt ℝ g x) (X Y Z : E → E)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y => g y (Y y) (Z y)) x (X x) =
      g x (coordCov (christoffel g) X Y x) (Z x) + g x (Y x) (coordCov (christoffel g) X Z x) := by
  rw [fderiv_metric_apply g x hg Y Z hY hZ,
    christoffel_metric_compat g U hU x hx hsymm hpos (X x) (Y x) (Z x)]
  simp only [coordCov, map_add, add_apply]
  ring

/-- The Christoffel symbol is homogeneous in its second slot: `Γ(v, c w) = c Γ(v, w)`, because
the Koszul expression is, and `g(x)` is positive definite. -/
theorem christoffel_smul_right [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v) (c : ℝ) (v w : E) :
    christoffel g x v (c • w) = c • christoffel g x v w := by
  refine eq_of_forall_apply_eq (g x) hpos fun z => ?_
  rw [christoffel_spec g x hpos, map_smul, smul_apply,
    christoffel_spec g x hpos]
  simp only [koszul, map_smul, smul_apply, smul_eq_mul]
  ring

/-- **Leibniz rule.** If `g(x)` is positive definite and `f`, `Y` are differentiable at `x`, then
`∇_X (f Y) = (Xf) Y + f ∇_X Y` at `x`: the product rule for `D(fY)` and the homogeneity of
`Γ(X, ·)`. -/
theorem leibniz [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v) (f : E → ℝ) (X Y : E → E)
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    coordCov (christoffel g) X (fun y => f y • Y y) x =
      fderiv ℝ f x (X x) • Y x + f x • coordCov (christoffel g) X Y x := by
  rw [coordCov, coordCov, fderiv_fun_smul hf hY, christoffel_smul_right g x hpos]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_add]
  abel

/-- The derivative of `y ↦ g(y)(a, b)` for fixed vectors `a`, `b` is `Dg(·)(a, b)`. -/
theorem fderiv_metric_const (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (hg : DifferentiableAt ℝ g x)
    (a b v : E) : fderiv ℝ (fun y => g y a b) x v = fderiv ℝ g x v a b := by
  have h := fderiv_metric_apply g x hg (fun _ => a) (fun _ => b) (differentiableAt_const a)
    (differentiableAt_const b) v
  simpa using h

/-- **Uniqueness.** Let `g(x)` be symmetric and positive definite, and `g` differentiable at `x`.
If symbols `Γ'` give a coordinate connection that is torsion-free and compatible with `g` at `x`
for differentiable fields, then `Γ'(x) = Γ(x)`. For constant fields `v`, `w` torsion-freeness
says `Γ'(x)(v,w) = Γ'(x)(w,v)`, and compatibility says
`Dg(v)(w,z) = g(Γ'(v,w), z) + g(w, Γ'(v,z))`. The Koszul combination of three such identities
gives `g(Γ'(v,w), z) = g(Γ(v,w), z)`, and positivity identifies the vectors. -/
theorem unique [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E)
    (hsymm : ∀ a b : E, g x a b = g x b a) (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v)
    (hg : DifferentiableAt ℝ g x) (Γ' : E → E → E → E)
    (htor : ∀ X Y : E → E, DifferentiableAt ℝ X x → DifferentiableAt ℝ Y x →
      coordCov Γ' X Y x - coordCov Γ' Y X x = VectorField.lieBracket ℝ X Y x)
    (hcompat : ∀ X Y Z : E → E, DifferentiableAt ℝ Y x → DifferentiableAt ℝ Z x →
      fderiv ℝ (fun y => g y (Y y) (Z y)) x (X x) =
        g x (coordCov Γ' X Y x) (Z x) + g x (Y x) (coordCov Γ' X Z x))
    (v w : E) : Γ' x v w = christoffel g x v w := by
  have hc : ∀ a b : E, coordCov Γ' (fun _ => a) (fun _ => b) x = Γ' x a b := by
    intro a b
    simp [coordCov]
  have hs : ∀ a b : E, Γ' x a b = Γ' x b a := by
    intro a b
    have h := htor (fun _ => a) (fun _ => b) (differentiableAt_const a) (differentiableAt_const b)
    rw [hc, hc] at h
    simpa [VectorField.lieBracket, sub_eq_zero] using h
  have hm : ∀ a b c : E, fderiv ℝ g x a b c = g x (Γ' x a b) c + g x b (Γ' x a c) := by
    intro a b c
    have h := hcompat (fun _ => a) (fun _ => b) (fun _ => c) (differentiableAt_const b)
      (differentiableAt_const c)
    rw [hc, hc, fderiv_metric_const g x hg] at h
    exact h
  refine eq_of_forall_apply_eq (g x) hpos fun z => ?_
  rw [christoffel_spec g x hpos]
  have h1 := hm v w z
  have h2 := hm w v z
  have h3 := hm z v w
  have e1 : g x w (Γ' x v z) = g x (Γ' x v z) w := hsymm _ _
  have e2 : g x v (Γ' x w z) = g x (Γ' x w z) v := hsymm _ _
  have e3 : g x (Γ' x w v) z = g x (Γ' x v w) z := by rw [hs w v]
  have e4 : g x (Γ' x z v) w = g x (Γ' x v z) w := by rw [hs z v]
  have e5 : g x v (Γ' x z w) = g x (Γ' x w z) v := by rw [hs z w, hsymm]
  simp only [koszul]
  linarith

end RicciFlow.Geometry.Metric.CoordinateLeviCivita
