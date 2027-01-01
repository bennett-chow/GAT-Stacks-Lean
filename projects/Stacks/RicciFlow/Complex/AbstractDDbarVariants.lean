/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.AbstractDDbar

/-! # Variants of the `∂∂̄`-lemma, in finite dimensions

This file adds the two other exactness hypotheses of the `∂∂̄`-lemma of the lesson
*Hodge theory* (`kahler-geometry/hodge-theory.html`, section `#ddbar-lemma`, of the
Differential Geometry Stacks Project) to the `∂`-exact version
`RicciFlow.Complex.AbstractDDbar.ddbar_lemma`.

Setting. `E` is a finite-dimensional complex inner product space and `∂ = del`,
`∂̄ = delbar : E → E` are complex linear maps with adjoints `∂*`, `∂̄*`
(Mathlib's `LinearMap.adjoint`). For a map `D` its Laplacian is `Δ_D = D D* + D* D`
(the nonnegative convention). We assume
`∂² = 0`, `∂̄² = 0`, `∂∂̄ = -∂̄∂`, `∂∂̄* = -∂̄*∂` and `Δ_∂ = Δ_∂̄`;
on a compact Kähler manifold the last two are the Kähler identities.

* `ddbar_lemma_of_delbar_exact`: if `α ∈ range ∂̄` and `∂α = 0`, then `α = ∂∂̄β`.
  This is `ddbar_lemma` with the roles of `∂` and `∂̄` exchanged. The exchanged hypotheses
  hold: `∂̄∂ = -∂∂̄` is a rearrangement, and `∂̄∂* = -∂*∂̄` is the adjoint of `∂∂̄* = -∂̄*∂`.
  The conclusion `α = ∂̄∂β` becomes `α = ∂∂̄(-β)`. Here `∂̄² = 0` is not used.
* `ddbar_lemma_of_d_exact`: if `α = ∂γ + ∂̄γ'` (that is, `α ∈ range ∂ ⊔ range ∂̄`) and
  `∂α = 0`, `∂̄α = 0`, then `α = ∂∂̄β`.

  Proof. Split `γ' = h + ∂a + ∂*b` with `Δ_∂ h = 0` (finite-dimensional Hodge splitting
  for `∂`). Since `Δ_∂̄ h = Δ_∂ h = 0`, also `∂̄h = 0`. Using `∂̄∂ = -∂∂̄` and
  `∂̄∂* = -∂*∂̄`,
  `α = ∂(γ - ∂̄a) - ∂*c` with `c = ∂̄b`.
  Apply `∂`: `∂² = 0` kills the first term, so `∂α = 0` gives `∂∂*c = 0`, and then
  `‖∂*c‖² = ⟪∂∂*c, c⟫ = 0`. Hence `α = ∂(γ - ∂̄a)` is `∂`-exact and `∂̄`-closed, and
  `ddbar_lemma` finishes.

Exactness is essential: with `∂ = ∂̄ = 0` on `ℂ`, the element `1` is closed for both
operators (indeed harmonic) but lies in neither range, and it is not `∂∂̄β`.
Closedness is needed too: `∂̄∂∂̄ = -∂∂̄∂̄ = 0` and `∂∂∂̄ = 0`, so every `∂∂̄β` is closed
for both operators (see `checks/AbstractDDbarVariantsChecks.lean`).
-/

namespace RicciFlow.Complex.AbstractDDbar

open LinearMap (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Taking adjoints in `∂∂̄* = -∂̄*∂` gives `∂̄∂* = -∂*∂̄`. -/
theorem adjoint_anticomm_swap (del delbar : E →ₗ[ℂ] E)
    (hanti' : del ∘ₗ adjoint delbar = -(adjoint delbar ∘ₗ del)) :
    delbar ∘ₗ adjoint del = -(adjoint del ∘ₗ delbar) := by
  have h := congrArg adjoint hanti'
  simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, map_neg] using h

/-- The `∂∂̄`-lemma for `∂̄`-exact elements, in finite dimensions. Let `∂ = del` and
`∂̄ = delbar` be complex linear maps of a finite-dimensional complex inner product space with
`∂² = 0`, `∂∂̄ = -∂̄∂`, `∂∂̄* = -∂̄*∂` and `Δ_∂ = Δ_∂̄`, where `Δ_D = D D* + D* D`.
If `α ∈ range ∂̄` and `∂α = 0`, then `α = ∂∂̄β` for some `β`.

This is `ddbar_lemma` with `∂` and `∂̄` exchanged: `∂² = 0` plays the role of `∂̄² = 0`,
the adjoint of `∂∂̄* = -∂̄*∂` gives the exchanged identity `∂̄∂* = -∂*∂̄`, and
`∂∂̄ = -∂̄∂` turns the conclusion `α = ∂̄∂β` into `α = ∂∂̄(-β)`. `∂̄² = 0` is not needed. -/
theorem ddbar_lemma_of_delbar_exact (del delbar : E →ₗ[ℂ] E) (hdd : del ∘ₗ del = 0)
    (hanti : del ∘ₗ delbar = -(delbar ∘ₗ del))
    (hanti' : del ∘ₗ adjoint delbar = -(adjoint delbar ∘ₗ del))
    (hlap : del ∘ₗ adjoint del + adjoint del ∘ₗ del =
      delbar ∘ₗ adjoint delbar + adjoint delbar ∘ₗ delbar)
    (α : E) (hα : α ∈ LinearMap.range delbar) (hcl : del α = 0) :
    ∃ β : E, α = del (delbar β) := by
  have hswap : delbar ∘ₗ del = -(del ∘ₗ delbar) := by rw [hanti, neg_neg]
  obtain ⟨β, hβ⟩ := ddbar_lemma delbar del hdd hswap
    (adjoint_anticomm_swap del delbar hanti') hlap.symm α hα hcl
  refine ⟨-β, ?_⟩
  have e := LinearMap.congr_fun hanti β
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at e
  rw [hβ, map_neg, map_neg, e, neg_neg]

/-- The `∂∂̄`-lemma for `d`-exact elements, in finite dimensions. Let `∂ = del` and
`∂̄ = delbar` be complex linear maps of a finite-dimensional complex inner product space with
`∂² = 0`, `∂̄² = 0`, `∂∂̄ = -∂̄∂`, `∂∂̄* = -∂̄*∂` and `Δ_∂ = Δ_∂̄`, where
`Δ_D = D D* + D* D`. If `α = ∂γ + ∂̄γ'` for some `γ, γ'` (that is,
`α ∈ range ∂ ⊔ range ∂̄`), `∂α = 0` and `∂̄α = 0`, then `α = ∂∂̄β` for some `β`.

Where the hypotheses enter: split `γ' = h + ∂a + ∂*b` with `Δ_∂ h = 0`; `Δ_∂ = Δ_∂̄`
gives `∂̄h = 0`; `∂∂̄ = -∂̄∂` and (by adjoints) `∂̄∂* = -∂*∂̄` rewrite
`α = ∂(γ - ∂̄a) - ∂*∂̄b`; `∂² = 0` and `∂α = 0` give `∂∂*∂̄b = 0`, hence `∂*∂̄b = 0`.
So `α` is `∂`-exact and `∂̄`-closed, and `ddbar_lemma` (which uses `∂̄² = 0`) applies. -/
theorem ddbar_lemma_of_d_exact (del delbar : E →ₗ[ℂ] E) (hdd : del ∘ₗ del = 0)
    (hbb : delbar ∘ₗ delbar = 0)
    (hanti : del ∘ₗ delbar = -(delbar ∘ₗ del))
    (hanti' : del ∘ₗ adjoint delbar = -(adjoint delbar ∘ₗ del))
    (hlap : del ∘ₗ adjoint del + adjoint del ∘ₗ del =
      delbar ∘ₗ adjoint delbar + adjoint delbar ∘ₗ delbar)
    (α : E) (hα : α ∈ LinearMap.range del ⊔ LinearMap.range delbar)
    (hdcl : del α = 0) (hcl : delbar α = 0) :
    ∃ β : E, α = del (delbar β) := by
  obtain ⟨u, ⟨γ, rfl⟩, v, ⟨γ', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hα
  obtain ⟨h, a, b, hh, rfl⟩ := hodge_decomposition del γ'
  have hbh : delbar h = 0 :=
    ((laplacian_eq_zero_iff delbar h).1 (by rw [← hlap]; exact hh)).1
  have e1 : delbar (del a) = -(del (delbar a)) := by
    have e := LinearMap.congr_fun hanti a
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at e
    rw [e, neg_neg]
  have e2 : delbar (adjoint del b) = -(adjoint del (delbar b)) := by
    simpa using LinearMap.congr_fun (adjoint_anticomm_swap del delbar hanti') b
  have hdd' : ∀ x, del (del x) = 0 := fun x => by
    simpa using LinearMap.congr_fun hdd x
  have hform : del γ + delbar (h + del a + adjoint del b) =
      del (γ - delbar a) - adjoint del (delbar b) := by
    rw [map_add, map_add, hbh, e1, e2, map_sub]
    abel
  rw [hform] at hdcl hcl ⊢
  have e3 : del (adjoint del (delbar b)) = 0 := by
    rw [map_sub, hdd', zero_sub, neg_eq_zero] at hdcl
    exact hdcl
  have hc : adjoint del (delbar b) = 0 := by
    have h3 := LinearMap.adjoint_inner_right del (adjoint del (delbar b)) (delbar b)
    rw [e3, inner_zero_left] at h3
    exact inner_self_eq_zero.1 h3
  rw [hc, sub_zero] at hcl ⊢
  exact ddbar_lemma del delbar hbb hanti hanti' hlap _ ⟨_, rfl⟩ hcl

end RicciFlow.Complex.AbstractDDbar
