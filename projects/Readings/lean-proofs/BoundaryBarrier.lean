/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # The second-order barrier step behind interior avoidance for minimal surfaces

Source: Differential Geometry Stacks Project, three theorems, minimal submanifolds,
Meeks–Yau, section "interior" (`/threetheorems/minimal-submanifolds/meeks-yau/#interior`).

The page excludes an interior contact point between a minimal surface and a strictly convex
barrier. Let `ρ` be a `C²` function on `ℝ³` whose Hessian `∇²ρ(p)` is positive on nonzero vectors
orthogonal to the gradient `∇ρ(p)`, and let `F` be a minimal immersion (mean curvature vector
`H = 0`). If `F(x) = p` and the tangent plane `dF(T_x)` is tangent to the level set `{ρ = ρ(p)}`,
then, with `e₁, e₂` an orthonormal frame of the tangent plane,
`Δ(ρ ∘ F)(x) = ∇²ρ(e₁, e₁) + ∇²ρ(e₂, e₂) + dρ(H) > 0`,
so `ρ ∘ F` has no interior local maximum at `x`. This file checks the two scalar steps.

* `hessian_nonpos_of_isLocalMax` (second-order necessary condition). If `f : E → ℝ` has
  Fréchet derivative `f'(y)` for all `y` near `x`, `f'` is differentiable at `x` with derivative
  `f''` (so `f''(v)(v)` is the second derivative of `t ↦ f(x + t v)` at `t = 0`), and `x` is a
  local maximum of `f`, then `f''(v)(v) ≤ 0` for every `v`. Summing over any finite family of
  vectors gives `trace_hessian_nonpos_of_isLocalMax`: the Hessian trace in any frame is `≤ 0`.
* `barrier_trace_pos` (sign of the barrier Laplacian). If a bilinear form `B` (the Hessian of `ρ`)
  is positive on nonzero vectors orthogonal to `g` (the gradient of `ρ`), the `e i` are orthonormal
  and orthogonal to `g`, and `H = 0`, then `∑ i, B (e i) (e i) + ⟪g, H⟫ > 0`.
* `not_isLocalMax_of_hessian_trace_eq` combines them: if the Hessian trace of `u = ρ ∘ F` in a
  frame `w` equals the barrier expression, `u` has no local maximum at `x`.

The chain-rule identity `Δ(ρ ∘ F) = ∑ ∇²ρ(e_i, e_i) + dρ(H)` for an immersion is not formalized
here; `not_isLocalMax_of_hessian_trace_eq` takes it as its stated hypothesis `htrace`. The
chain rule itself, `Δ(ρ ∘ F) = ∑ᵢ D²ρ(dF(wᵢ), dF(wᵢ)) + dρ(ΔF)` in orthonormal domain
coordinates `wᵢ`, holds for every smooth `F`, including at a branch point of a conformal
harmonic map, where `dF = 0` and `ΔF = 0` and both sides vanish. What needs the immersion is the
next step: an orthonormal image frame `eᵢ = dF(wᵢ)/|dF(wᵢ)|` tangent to the level set, which
makes the trace strictly positive. The page's interior argument applies at immersed points.
-/

namespace RicciFlow.MeasureTheory.BoundaryBarrier

open Filter Topology

/-- One-variable second-order necessary condition. If `g : ℝ → ℝ` has derivative `g' t` at every
`t` near `0`, the derivative `g'` itself has derivative `a` at `0`, and `0` is a local maximum of
`g`, then `a ≤ 0`.

Proof: if `a > 0`, Mathlib's sufficient second-derivative test (with `g'(0) = 0` by Fermat) makes
`0` also a local minimum, so `g` is constant near `0`; then `g' = 0` near `0` and `a = 0`. -/
theorem deriv2_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {a : ℝ}
    (h1 : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (h2 : HasDerivAt g' a 0)
    (hmax : IsLocalMax g 0) : a ≤ 0 := by
  by_contra ha'
  have ha : 0 < a := not_le.mp ha'
  have hd0 : HasDerivAt g (g' 0) 0 := h1.self_of_nhds
  have hg'0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hd0
  have hderiv : deriv g =ᶠ[𝓝 0] g' := h1.mono fun t ht => ht.deriv
  have hdd : deriv (deriv g) 0 = a := by rw [hderiv.deriv_eq]; exact h2.deriv
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact ha) (by rw [hd0.deriv, hg'0])
      hd0.continuousAt
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), g t = g 0 :=
    (hmax.and hmin).mono fun t ht => le_antisymm ht.1 ht.2
  have hzero : g' =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds, h1] with t ht hdt
    have hc : HasDerivAt g 0 t :=
      (hasDerivAt_const t (g 0)).congr_of_eventuallyEq ht
    exact hdt.unique hc
  have := (h2.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  linarith

/-- **Second-order necessary condition at a local maximum.** Let `f : E → ℝ` on a real normed
space have Fréchet derivative `f' y` at every `y` near `x`, and let `f'` be differentiable at `x`
with derivative `f'' : E →L E →L ℝ`; thus `f'' v v` is the second derivative at `t = 0` of
`t ↦ f (x + t • v)`, the Hessian of `f` at `x` evaluated on `(v, v)`. If `x` is a local maximum
of `f`, then `f'' v v ≤ 0` for every `v`. The local-maximum hypothesis is used through the
restriction of `f` to the line `t ↦ x + t • v`. -/
theorem hessian_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) (h2 : HasFDerivAt f' f'' x)
    (hmax : IsLocalMax f x) (v : E) : f'' v v ≤ 0 := by
  set φ : ℝ → E := fun t => x + t • v with hφ
  have hφd : ∀ t, HasDerivAt φ v t := fun t => by
    have := ((hasDerivAt_id t).smul_const v).const_add x
    rw [one_smul] at this
    exact this
  have hφ0 : φ 0 = x := by simp [hφ]
  have hφc : ContinuousAt φ 0 := (hφd 0).continuousAt
  have h1' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (f ∘ φ) (f' (φ t) v) t := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), HasFDerivAt f (f' (φ t)) (φ t) :=
      hφc.eventually (p := fun y => HasFDerivAt f (f' y) y) (by rw [hφ0]; exact h1)
    filter_upwards [this] with t ht
    exact ht.comp_hasDerivAt t (hφd t)
  have h2' : HasDerivAt (fun t => f' (φ t) v) (f'' v v) 0 := by
    have hc : HasDerivAt (fun t => f' (φ t)) (f'' v) 0 := by
      have := h2
      rw [← hφ0] at this
      exact this.comp_hasDerivAt 0 (hφd 0)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hc
  have hmax' : IsLocalMax (f ∘ φ) 0 := by
    have := hmax
    rw [← hφ0] at this
    exact this.comp_continuous hφc
  exact deriv2_nonpos_of_isLocalMax h1' h2' hmax'

/-- **Hessian trace at a local maximum.** Under the hypotheses of
`hessian_nonpos_of_isLocalMax`, the sum `∑ i, f'' (w i) (w i)` over any finite family of vectors
`w` is `≤ 0`. For an orthonormal frame `w` this sum is the Laplacian of `f` at `x`. -/
theorem trace_hessian_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) (h2 : HasFDerivAt f' f'' x)
    (hmax : IsLocalMax f x) (w : ι → E) : ∑ i, f'' (w i) (w i) ≤ 0 :=
  Finset.sum_nonpos fun i _ => hessian_nonpos_of_isLocalMax h1 h2 hmax (w i)

/-- **Sign of the barrier Laplacian.** Let `B` be a bilinear form on a real inner product space
(the Hessian `∇²ρ(p)` of the barrier function), `g` a vector (the gradient `∇ρ(p)`), and assume
`B v v > 0` for every nonzero `v` orthogonal to `g` (strict convexity of the level set). Let
`e : ι → V` be an orthonormal frame (of the tangent plane `dF(T_x)`), nonempty and orthogonal to
`g` (tangency to the level set `{ρ = ρ(p)}`), and let `H = 0` (minimality). Then
`∑ i, B (e i) (e i) + ⟪g, H⟫ > 0`. Orthonormality is used only to know `e i ≠ 0`, the tangency to
apply the convexity hypothesis, nonemptiness to make the sum strictly positive, and `H = 0` to
kill the term `dρ(H) = ⟪g, H⟫`. -/
theorem barrier_trace_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [Nonempty ι] (B : V →L[ℝ] V →L[ℝ] ℝ) (g H : V) (e : ι → V)
    (hB : ∀ v : V, v ≠ 0 → inner ℝ v g = 0 → 0 < B v v) (he : Orthonormal ℝ e)
    (htan : ∀ i, inner ℝ (e i) g = 0) (hH : H = 0) :
    0 < ∑ i, B (e i) (e i) + inner ℝ g H := by
  subst hH
  rw [inner_zero_right, add_zero]
  exact Finset.sum_pos (fun i _ => hB (e i) (he.ne_zero i) (htan i)) Finset.univ_nonempty

/-- **No interior contact with a strictly convex barrier.** Let `u : E → ℝ` (the function
`ρ ∘ F` in local coordinates) have Fréchet derivative `u' y` near `x` and second derivative
`u''` at `x`, and let `w` be a frame in which the Hessian trace of `u` at `x` equals the barrier
expression `∑ i, B (e i) (e i) + ⟪g, H⟫` (hypothesis `htrace`; this is the chain-rule identity
`Δ(ρ ∘ F) = ∑ ∇²ρ(e_i, e_i) + dρ(H)` for an immersion, which is not formalized here). Under the
barrier hypotheses of `barrier_trace_pos`, `x` is not a local maximum of `u`. -/
theorem not_isLocalMax_of_hessian_trace_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : E → ℝ} {u' : E → E →L[ℝ] ℝ} {u'' : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt u (u' y) y) (h2 : HasFDerivAt u' u'' x)
    (w : ι → E) (B : V →L[ℝ] V →L[ℝ] ℝ) (g H : V) (e : ι → V)
    (hB : ∀ v : V, v ≠ 0 → inner ℝ v g = 0 → 0 < B v v) (he : Orthonormal ℝ e)
    (htan : ∀ i, inner ℝ (e i) g = 0) (hH : H = 0)
    (htrace : ∑ i, u'' (w i) (w i) = ∑ i, B (e i) (e i) + inner ℝ g H) :
    ¬ IsLocalMax u x := fun hmax => by
  have h := trace_hessian_nonpos_of_isLocalMax h1 h2 hmax w
  have hp := barrier_trace_pos B g H e hB he htan hH
  linarith

end RicciFlow.MeasureTheory.BoundaryBarrier
