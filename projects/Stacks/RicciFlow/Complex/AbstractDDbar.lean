/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The `∂∂̄`-lemma from Laplacian identities, in finite dimensions

This file checks the linear algebra behind the `∂∂̄`-lemma of the lesson *Hodge theory*
(`kahler-geometry/hodge-theory.html`, sections `#harmonic-orthogonality`, `#decomposition`
and `#ddbar-lemma`, of the Differential Geometry Stacks Project).

Let `E` be a finite-dimensional complex inner product space and `D : E → E` a complex linear
map with adjoint `D*` (Mathlib's `LinearMap.adjoint`, defined by `⟪D* x, y⟫ = ⟪x, D y⟫`).
The Laplacian of `D` is `Δ_D = D D* + D* D`, with this (nonnegative) sign convention, so that
`⟪Δ_D x, x⟫ = ‖D* x‖² + ‖D x‖²`. An element `h` with `Δ_D h = 0` is called harmonic.

* `laplacian_eq_zero_iff`: `Δ_D x = 0` if and only if `D x = 0` and `D* x = 0`.
  The proof reads off the identity above.
* `harmonic_inner_eq_zero`: a harmonic element is orthogonal to `range D` and to `range D*`,
  since `⟪x, D y⟫ = ⟪D* x, y⟫` and `⟪x, D* y⟫ = ⟪D x, y⟫`.
* `hodge_decomposition`: every `γ` is `h + D a + D* b` with `h` harmonic. Split
  `γ` along `K = range D + range D*` and its orthogonal complement; an element orthogonal to
  `K` has `D z = 0` and `D* z = 0`, so it is harmonic. (With `D² = 0` the three pieces are
  mutually orthogonal, but existence of the splitting does not need `D² = 0`.)
* `ddbar_lemma`: let `∂, ∂̄ : E → E` satisfy `∂̄² = 0`, `∂∂̄ = -∂̄∂`, `∂∂̄* = -∂̄*∂` and
  `Δ_∂ = Δ_∂̄` (on a compact Kähler manifold the last two are the Kähler identities).
  If `α = ∂γ` and `∂̄α = 0`, then `α = ∂∂̄β` for some `β`.

  Proof. Write `γ = h + ∂̄a + ∂̄*b` with `Δ_∂̄ h = 0`. Since `Δ_∂ h = Δ_∂̄ h = 0`, also
  `∂h = 0`. Hence `α = ∂∂̄a + ∂∂̄*b = ∂∂̄a - ∂̄*∂b`. Now `∂̄∂∂̄a = -∂∂̄∂̄a = 0`, so the
  hypothesis `∂̄α = 0` says `∂̄∂̄*c = 0` with `c = ∂b`. Then
  `‖∂̄*c‖² = ⟪∂̄∂̄*c, c⟫ = 0`, so `∂̄*c = 0` and `α = ∂∂̄a`; take `β = a`.

The condition `∂² = 0` is not used, so it is not assumed. Exactness `α ∈ range ∂` is
essential: with `∂ = ∂̄ = 0` on `ℂ`, the element `α = 1` is closed for both operators
(indeed harmonic) but is not of the form `∂∂̄β` (see `checks/AbstractDDbarChecks.lean`).
-/

namespace RicciFlow.Complex.AbstractDDbar

open LinearMap (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The energy identity for the Laplacian `Δ_D = D D* + D* D` (nonnegative convention):
`⟪Δ_D x, x⟫ = ⟪D* x, D* x⟫ + ⟪D x, D x⟫`, that is `‖D* x‖² + ‖D x‖²`.
It uses only the defining property of the adjoint. -/
theorem inner_laplacian_apply_self (D : E →ₗ[ℂ] E) (x : E) :
    inner ℂ ((D ∘ₗ adjoint D + adjoint D ∘ₗ D) x) x =
      inner ℂ (adjoint D x) (adjoint D x) + inner ℂ (D x) (D x) := by
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_add_left,
    LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right D (adjoint D x) x]

/-- Harmonic elements: `Δ_D x = 0`, where `Δ_D = D D* + D* D`, holds exactly when `D x = 0`
and `D* x = 0`. That is, `ker Δ_D = ker D ∩ ker D*`. No condition such as `D² = 0` is needed;
the forward direction takes real parts in `inner_laplacian_apply_self`, where both terms
are nonnegative. -/
theorem laplacian_eq_zero_iff (D : E →ₗ[ℂ] E) (x : E) :
    (D ∘ₗ adjoint D + adjoint D ∘ₗ D) x = 0 ↔ D x = 0 ∧ adjoint D x = 0 := by
  constructor
  · intro h
    have h0 := inner_laplacian_apply_self D x
    rw [h, inner_zero_left] at h0
    have h1 := congrArg RCLike.re h0
    rw [map_zero, map_add] at h1
    have ha := inner_self_nonneg (𝕜 := ℂ) (x := adjoint D x)
    have hb := inner_self_nonneg (𝕜 := ℂ) (x := D x)
    exact ⟨re_inner_self_nonpos.1 (by linarith), re_inner_self_nonpos.1 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Harmonic orthogonality: if `Δ_D x = 0` (with `Δ_D = D D* + D* D`), then `x` is orthogonal
to `range D` and to `range D*`: `⟪x, D y⟫ = 0` and `⟪x, D* y⟫ = 0` for every `y`.
This uses `D* x = 0` for the first and `D x = 0` for the second
(`laplacian_eq_zero_iff`). -/
theorem harmonic_inner_eq_zero (D : E →ₗ[ℂ] E) (x : E)
    (hx : (D ∘ₗ adjoint D + adjoint D ∘ₗ D) x = 0) (y : E) :
    inner ℂ x (D y) = 0 ∧ inner ℂ x (adjoint D y) = 0 := by
  obtain ⟨h1, h2⟩ := (laplacian_eq_zero_iff D x).1 hx
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.adjoint_inner_left, h2, inner_zero_left]
  · rw [LinearMap.adjoint_inner_right, h1, inner_zero_left]

/-- Finite-dimensional Hodge splitting: every `γ ∈ E` can be written `γ = h + D a + D* b`
with `h` harmonic, `Δ_D h = 0` where `Δ_D = D D* + D* D`. The element `h` is the component
of `γ` orthogonal to `range D + range D*`; finite dimensionality makes that subspace
complete, so the orthogonal projection exists. `D² = 0` is not needed for existence. -/
theorem hodge_decomposition (D : E →ₗ[ℂ] E) (γ : E) :
    ∃ h a b : E, (D ∘ₗ adjoint D + adjoint D ∘ₗ D) h = 0 ∧
      γ = h + D a + adjoint D b := by
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    (LinearMap.range D ⊔ LinearMap.range (adjoint D)).exists_add_mem_mem_orthogonal γ
  obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  have hDz : D z = 0 := by
    refine inner_self_eq_zero (𝕜 := ℂ) |>.1 ?_
    rw [← LinearMap.adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right (S := LinearMap.range D)
        (LinearMap.mem_range_self (adjoint D) (D z))) hz
  have hDsz : adjoint D z = 0 := by
    refine inner_self_eq_zero (𝕜 := ℂ) |>.1 ?_
    rw [LinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_left (T := LinearMap.range (adjoint D))
        (LinearMap.mem_range_self D (adjoint D z))) hz
  exact ⟨z, a, b, (laplacian_eq_zero_iff D z).2 ⟨hDz, hDsz⟩, by abel⟩

/-- The `∂∂̄`-lemma in finite dimensions. Let `∂ = del` and `∂̄ = delbar` be complex linear
maps of a finite-dimensional complex inner product space, with adjoints `∂*`, `∂̄*`, such that
`∂̄² = 0`, `∂∂̄ = -∂̄∂`, `∂∂̄* = -∂̄*∂` and `Δ_∂ = Δ_∂̄`, where `Δ_D = D D* + D* D`.
If `α ∈ range ∂` and `∂̄α = 0`, then `α = ∂∂̄β` for some `β`.

Where the hypotheses enter: `Δ_∂ = Δ_∂̄` makes the harmonic part `h` of the Hodge splitting
`∂`-closed; `∂̄² = 0` with `∂∂̄ = -∂̄∂` makes `∂̄∂∂̄a = 0`; `∂∂̄* = -∂̄*∂` turns the remaining
term into `-∂̄*∂b`, which `∂̄α = 0` forces to vanish. `∂² = 0` is not needed.
Exactness of `α` cannot be weakened to `∂α = 0`: harmonic elements are a counterexample. -/
theorem ddbar_lemma (del delbar : E →ₗ[ℂ] E) (hbb : delbar ∘ₗ delbar = 0)
    (hanti : del ∘ₗ delbar = -(delbar ∘ₗ del))
    (hanti' : del ∘ₗ adjoint delbar = -(adjoint delbar ∘ₗ del))
    (hlap : del ∘ₗ adjoint del + adjoint del ∘ₗ del =
      delbar ∘ₗ adjoint delbar + adjoint delbar ∘ₗ delbar)
    (α : E) (hα : α ∈ LinearMap.range del) (hcl : delbar α = 0) :
    ∃ β : E, α = del (delbar β) := by
  obtain ⟨γ, rfl⟩ := hα
  obtain ⟨h, a, b, hh, rfl⟩ := hodge_decomposition delbar γ
  have hdh : del h = 0 := ((laplacian_eq_zero_iff del h).1 (by rw [hlap]; exact hh)).1
  have e1 : del (adjoint delbar b) = -(adjoint delbar (del b)) := by
    simpa using LinearMap.congr_fun hanti' b
  have e2 : delbar (del (delbar a)) = 0 := by
    have h1 := LinearMap.congr_fun hanti (delbar a)
    have h2 := LinearMap.congr_fun hbb a
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply] at h1 h2
    rw [h2, map_zero] at h1
    exact neg_eq_zero.1 h1.symm
  have e3 : delbar (adjoint delbar (del b)) = 0 := by
    simpa [hdh, e1, e2] using hcl
  have hc : adjoint delbar (del b) = 0 := by
    have h3 := LinearMap.adjoint_inner_right delbar (adjoint delbar (del b)) (del b)
    rw [e3, inner_zero_left] at h3
    exact inner_self_eq_zero.1 h3
  refine ⟨a, ?_⟩
  rw [map_add, map_add, hdh, e1, hc, neg_zero, zero_add, add_zero]

end RicciFlow.Complex.AbstractDDbar
