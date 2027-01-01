/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Christoffel symbols from the Koszul formula in one chart

Source: DG Stacks, `metric-and-connection/#christoffel-formula` and `#koszul-formula`
(ricciflow.org).

Let `E` be a finite-dimensional real normed space (a chart domain), `U ⊆ E` open, and
`g : E → (E →L[ℝ] E →L[ℝ] ℝ)` a family of bilinear forms. On `U` each `g(y)` is symmetric,
and `g(x)` is positive definite at the base point `x ∈ U`. Write `Dg(v)` for the
Fréchet derivative of `g` at `x` in the direction `v`; it is again a bilinear form.
The Christoffel symbol `Γ(v,w) ∈ E` is the unique vector with the Koszul identity
`2 g(Γ(v,w), z) = Dg(v)(w,z) + Dg(w)(v,z) − Dg(z)(v,w)` for every `z`.
In coordinates, with `v = ∂_i`, `w = ∂_j`, `z = ∂_l`, this is
`Γ_{ij}^k g_{kl} = ½ (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})`.

We prove:
* `christoffel_spec`: `Γ` satisfies the Koszul identity (positive definiteness gives a
  Riesz representative, in finite dimension);
* `christoffel_symm`: `Γ(v,w) = Γ(w,v)` (the connection `D_X Y + Γ(X,Y)` is torsion-free);
* `christoffel_metric_compat`: `Dg(v)(w,z) = g(Γ(v,w),z) + g(w,Γ(v,z))`
  (the connection is compatible with `g`);
* `christoffel_unique`: any symmetric `Γ'` satisfying metric compatibility equals `Γ`.

Differentiability of `g` is not assumed: `fderiv` is zero where `g` is not differentiable,
and the identities hold in that case too. In applications `g` is smooth.

Future work: identify the connection `X ↦ DY(X) + Γ(X, Y)` with Mathlib's
`CovariantDerivative.leviCivitaConnection` through `IsLeviCivitaConnection.uniqueness`. Mathlib
states these for a Riemannian bundle structure on the tangent bundle, so the bridge first needs
that structure built from a chart metric `g`.
-/

namespace RicciFlow.Geometry.ChristoffelKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Koszul expression `½ (Dg(v)(w,z) + Dg(w)(v,z) − Dg(z)(v,w))`, where
`Dg(v) = fderiv ℝ g x v` is the derivative of the metric at `x` in the direction `v`.
It is the right-hand side `g(Γ(v,w), z)` of the Christoffel formula. -/
noncomputable def koszul (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w z : E) : ℝ :=
  (fderiv ℝ g x v w z + fderiv ℝ g x w v z - fderiv ℝ g x z v w) / 2

open Classical in
/-- The Christoffel symbol `Γ(v,w)` of `g` at `x`: a vector `y` with
`g(x)(y, z) = koszul g x v w z` for all `z`, chosen when one exists, and `0` otherwise.
When `g(x)` is positive definite and `E` is finite-dimensional such a `y` exists and is unique
(`christoffel_spec`), so the junk value `0` is never used. -/
noncomputable def christoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) : E :=
  if h : ∃ y : E, ∀ z, g x y z = koszul g x v w z then h.choose else 0

/-- If `g(y)` is symmetric for all `y` in an open set `U ∋ x`, then each directional
derivative `Dg(v)` at `x` is symmetric. -/
theorem fderiv_apply_symm (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (hU : IsOpen U) (x : E)
    (hx : x ∈ U) (hsymm : ∀ y ∈ U, ∀ a b : E, g y a b = g y b a) (v a b : E) :
    fderiv ℝ g x v a b = fderiv ℝ g x v b a := by
  by_cases hd : DifferentiableAt ℝ g x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  have key : ∀ a b : E, fderiv ℝ (fun y => g y a b) x v = fderiv ℝ g x v a b := by
    intro a b
    have hga : DifferentiableAt ℝ (fun y => g y a) x := hd.clm_apply (differentiableAt_const a)
    rw [fderiv_clm_apply hga (differentiableAt_const b),
      fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  have hev : (fun y => g y a b) =ᶠ[nhds x] (fun y => g y b a) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hsymm y hy a b
  rw [← key a b, ← key b a, hev.fderiv_eq]

/-- Nondegeneracy: a positive definite bilinear form `B` determines a vector from its values
`B(y, ·)`. -/
theorem eq_of_forall_apply_eq (B : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v : E, v ≠ 0 → 0 < B v v)
    {a b : E} (h : ∀ z, B a z = B b z) : a = b := by
  by_contra hab
  have h0 := hpos (a - b) (sub_ne_zero.mpr hab)
  have : B (a - b) (a - b) = 0 := by
    rw [show B (a - b) = B a - B b from map_sub B a b]
    simp [h]
  linarith

/-- Riesz representation for a positive definite bilinear form `B` on a finite-dimensional
space: every linear functional `φ` is `B(y, ·)` for some `y`. Positivity gives injectivity
of `y ↦ B(y, ·)`, and equal dimensions give surjectivity. -/
theorem exists_apply_eq [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) (φ : E →ₗ[ℝ] ℝ) : ∃ y : E, ∀ z, B y z = φ z := by
  let f : E →ₗ[ℝ] Module.Dual ℝ E := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
  have hinj : Function.Injective f := by
    intro a b hab
    refine eq_of_forall_apply_eq B hpos fun z => ?_
    exact LinearMap.congr_fun hab z
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj
  obtain ⟨y, hy⟩ := hsurj φ
  exact ⟨y, fun z => LinearMap.congr_fun hy z⟩

/-- The Koszul expression is linear in its last slot `z`. -/
noncomputable def koszulLinear (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) : E →ₗ[ℝ] ℝ where
  toFun := koszul g x v w
  map_add' a b := by
    simp only [koszul, map_add, add_apply]
    ring
  map_smul' c a := by
    simp only [koszul, map_smul, smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- **Christoffel formula.** If `g(x)` is positive definite and `E` is finite-dimensional,
then `g(Γ(v,w), z) = ½ (Dg(v)(w,z) + Dg(w)(v,z) − Dg(z)(v,w))` for all `v, w, z`. -/
theorem christoffel_spec [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v) (v w z : E) :
    g x (christoffel g x v w) z = koszul g x v w z := by
  have h : ∃ y : E, ∀ z, g x y z = koszul g x v w z :=
    exists_apply_eq (g x) hpos (koszulLinear g x v w)
  unfold christoffel
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec z

/-- **Torsion-freeness.** If `g` is symmetric on an open set `U ∋ x`, then
`Γ(v,w) = Γ(w,v)`: the Koszul expression is symmetric in `v, w` because `Dg(z)` is
symmetric. No positivity is needed. -/
theorem christoffel_symm (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (hU : IsOpen U) (x : E)
    (hx : x ∈ U) (hsymm : ∀ y ∈ U, ∀ a b : E, g y a b = g y b a) (v w : E) :
    christoffel g x v w = christoffel g x w v := by
  have hk : koszul g x v w = koszul g x w v := by
    funext z
    simp only [koszul]
    rw [fderiv_apply_symm g U hU x hx hsymm z v w]
    ring
  unfold christoffel
  rw [hk]

/-- **Metric compatibility.** If `g` is symmetric on an open set `U ∋ x` and `g(x)` is
positive definite, then `Dg(v)(w,z) = g(Γ(v,w), z) + g(w, Γ(v,z))`. Adding the Koszul
identities for `(v,w,z)` and `(v,z,w)` cancels the `Dg(w)` and `Dg(z)` terms, and the
symmetry of `Dg(v)` doubles the remaining term. -/
theorem christoffel_metric_compat [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set E) (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (hsymm : ∀ y ∈ U, ∀ a b : E, g y a b = g y b a)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v) (v w z : E) :
    fderiv ℝ g x v w z = g x (christoffel g x v w) z + g x w (christoffel g x v z) := by
  rw [hsymm x hx w, christoffel_spec g x hpos, christoffel_spec g x hpos]
  simp only [koszul]
  rw [fderiv_apply_symm g U hU x hx hsymm v z w]
  ring

/-- **Uniqueness (Koszul).** Let `g` be symmetric on an open set `U ∋ x` with `g(x)` positive
definite. If `Γ'` is symmetric and metric compatible at `x`, that is
`Dg(v)(w,z) = g(Γ'(v,w), z) + g(w, Γ'(v,z))`, then `Γ' = Γ`. Adding the compatibility
identities for `(v,w,z)` and `(w,v,z)` and subtracting the one for `(z,v,w)` gives
`2 g(Γ'(v,w), z)` equal to the Koszul expression; positivity then identifies the vectors.
Only the symmetry of `g(x)` itself is used here, so the openness of `U` is not needed. -/
theorem christoffel_unique [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set E) (_hU : IsOpen U) (x : E) (hx : x ∈ U)
    (hsymm : ∀ y ∈ U, ∀ a b : E, g y a b = g y b a)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g x v v) (Γ' : E → E → E)
    (hΓ'symm : ∀ v w : E, Γ' v w = Γ' w v)
    (hΓ'compat : ∀ v w z : E, fderiv ℝ g x v w z = g x (Γ' v w) z + g x w (Γ' v z))
    (v w : E) : Γ' v w = christoffel g x v w := by
  refine eq_of_forall_apply_eq (g x) hpos fun z => ?_
  rw [christoffel_spec g x hpos]
  have h1 := hΓ'compat v w z
  have h2 := hΓ'compat w v z
  have h3 := hΓ'compat z v w
  have e1 : g x w (Γ' v z) = g x (Γ' v z) w := hsymm x hx _ _
  have e2 : g x v (Γ' w z) = g x (Γ' w z) v := hsymm x hx _ _
  have e3 : g x (Γ' w v) z = g x (Γ' v w) z := by rw [hΓ'symm w v]
  have e4 : g x (Γ' z v) w = g x (Γ' v z) w := by rw [hΓ'symm z v]
  have e5 : g x v (Γ' z w) = g x (Γ' w z) v := by rw [hΓ'symm z w, hsymm x hx]
  simp only [koszul]
  linarith

end RicciFlow.Geometry.ChristoffelKoszul
