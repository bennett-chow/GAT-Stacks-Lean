/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import RicciFlow.Geometry.Curvature.ConstantCurvature

/-! # Schur's theorem: the Einstein form and the passage from `df = 0` to constancy

This file finishes the analytic part of Schur's theorem, **conditional on the second Bianchi
identity**, which is taken as a hypothesis. It does not prove the full geometric Schur theorem
on a Riemannian manifold.

Let `E` be a real inner product space of dimension `n`, with an orthonormal basis
`e₁, …, eₙ`, and let `U ⊆ E` be open. We work in flat coordinates with this constant frame,
so the covariant derivative of a field is its ordinary derivative `fderiv`.

**(b) Einstein form.** Let `Ric(y)(v, w)` be a field of bilinear forms on `U` and `f : U → ℝ`
a function with `Ric = f g`, that is `Ric(y)(v, w) = f(y) ⟨v, w⟩` for `y ∈ U`. Its trace is the
scalar curvature `s = Σᵢ Ric(eᵢ, eᵢ) = n f`. Suppose the *contracted second Bianchi identity*
`div Ric = ½ ds` holds on `U`, written in the frame as

  `Σᵢ (D_{eᵢ} Ric)(eᵢ, w) = ½ ds(w)` for every vector `w`.

The left side is `Σᵢ ⟨eᵢ, w⟩ df(eᵢ) = df(w)`, the right side is `½ n df(w)`. Hence
`(n − 2) df = 0` (`einstein_sub_two_smul_fderiv_eq_zero`), and `df = 0` when `n ≥ 3`
(`einstein_fderiv_eq_zero`).

**(c) Assembly.** On an open *preconnected* set, a differentiable function with `df ≡ 0` is
constant (Mathlib's `IsOpen.is_const_of_fderiv_eq_zero`). Combined with (b) this gives
`einstein_isConst`; combined with the pointwise core `schur_pointwise` of
`RicciFlow.Geometry.ConstantCurvature` (part (a), with `λ = dk` at each point) it gives
`schur_isConst`.

**Dimension two.** For `n = 2` the identity `(n − 2) df = 0` says nothing. Indeed every
differentiable function `f` on an open subset of `ℝ²` satisfies the Bianchi hypothesis with
`Ric = f g` (both sides equal `df(w)`), so `f` need not be constant. This is recorded in
`checks/SchurTheoremChecks.lean`. (At points where `f` has no derivative Lean's `fderiv` is `0`
by convention; the constancy step genuinely needs differentiability of `f`.)

**What is assumed.** The geometric input — the contracted (resp. full) second Bianchi identity,
and `∇g = 0` turning `∇(f g)` into `df ⊗ g` (resp. `∇(k R₀)` into `dk ⊗ R₀`) — is not proved
here; it enters as a hypothesis. On a manifold one evaluates at a point in normal coordinates;
the manifold version of the Bianchi identity is in Ziyang Qin's `DifferentialGeometry` library
(`second_bianchi_levi_civita_metric`), which this file does not use.

Source: the Differential Geometry Stacks Project, `foundations/schur/` ("The one use of
dimension at least three", "The same proof with three vectors", "Failure in dimension two") and
`foundations/ricci-trace/` (ricciflow.org).
-/

namespace RicciFlow.Geometry.Curvature.SchurTheorem

open scoped RealInnerProductSpace

open RicciFlow.Geometry.ConstantCurvature

/-- **Einstein form of Schur's theorem, without the dimension hypothesis.**
Let `e` be an orthonormal basis of `E` (`n = dim E` vectors), `U ⊆ E` open, `Ric(y)(v, w)` a
field with `Ric = f g` on `U` (hypothesis `hEin`), and suppose the contracted Bianchi identity
`Σᵢ D_{eᵢ}(Ric(·)(eᵢ, w)) = ½ D_w s` holds on `U`, where `s = Σᵢ Ric(eᵢ, eᵢ)` is the scalar
curvature (hypothesis `hB`). Then `(n − 2) df = 0` at every point of `U`.
Openness of `U` (`hU`) lets us differentiate the identity `Ric = f g`, which holds only on `U`.
No differentiability of `f` is assumed: where `f` is not differentiable, `fderiv` is `0`. -/
theorem einstein_sub_two_smul_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {U : Set E}
    (hU : IsOpen U) (Ric : E → E → E → ℝ) (f : E → ℝ)
    (hEin : ∀ y ∈ U, ∀ v w : E, Ric y v w = f y * inner ℝ v w)
    (hB : ∀ x ∈ U, ∀ w : E, ∑ i, fderiv ℝ (fun y => Ric y (e i) w) x (e i) =
      (1 / 2 : ℝ) * fderiv ℝ (fun y => ∑ i, Ric y (e i) (e i)) x w) :
    ∀ x ∈ U, ((Module.finrank ℝ E : ℝ) - 2) • fderiv ℝ f x = 0 := by
  intro x hx
  by_cases hd : DifferentiableAt ℝ f x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  have hn : (Module.finrank ℝ E : ℝ) = Fintype.card ι := by
    rw [Module.finrank_eq_card_basis e.toBasis]
  -- Step 1: `D(Ric(·)(eᵢ, w)) = ⟨eᵢ, w⟩ df`, since `Ric(y)(eᵢ, w) = ⟨eᵢ, w⟩ f(y)` near `x`.
  have h1 : ∀ i w, fderiv ℝ (fun y => Ric y (e i) w) x = ⟪e i, w⟫ • fderiv ℝ f x := by
    intro i w
    have heq : (fun y => Ric y (e i) w) =ᶠ[nhds x] fun y => ⟪e i, w⟫ * f y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => by simp only [hEin y hy]; ring)
    rw [heq.fderiv_eq, fderiv_const_mul hd]
  -- Step 2: `s = n f` near `x`, so `ds = n df`.
  have h2 : fderiv ℝ (fun y => ∑ i, Ric y (e i) (e i)) x =
      (Fintype.card ι : ℝ) • fderiv ℝ f x := by
    have heq : (fun y => ∑ i, Ric y (e i) (e i)) =ᶠ[nhds x]
        fun y => (Fintype.card ι : ℝ) * f y := by
      refine Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ?_)
      simp only [hEin y hy, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [heq.fderiv_eq, fderiv_const_mul hd]
  ext w
  have hw := hB x hx w
  simp only [h1, h2, smul_apply, smul_eq_mul] at hw
  -- Step 3: the divergence side is `Σᵢ ⟨eᵢ, w⟩ df(eᵢ) = df(w)`.
  have h3 : ∑ i, ⟪e i, w⟫ * fderiv ℝ f x (e i) = fderiv ℝ f x w := by
    conv_rhs => rw [← e.sum_repr' w]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [h3] at hw
  simp only [smul_apply, smul_eq_mul, zero_apply, hn]
  linarith

/-- **Einstein form of Schur's theorem** (dimension at least three). Under the hypotheses of
`einstein_sub_two_smul_fderiv_eq_zero` and `n = dim E ≥ 3` (hypothesis `hn`), `df = 0` at every
point of `U`: divide `(n − 2) df = 0` by `n − 2 ≠ 0`. -/
theorem einstein_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (hn : 3 ≤ Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (Ric : E → E → E → ℝ) (f : E → ℝ)
    (hEin : ∀ y ∈ U, ∀ v w : E, Ric y v w = f y * inner ℝ v w)
    (hB : ∀ x ∈ U, ∀ w : E, ∑ i, fderiv ℝ (fun y => Ric y (e i) w) x (e i) =
      (1 / 2 : ℝ) * fderiv ℝ (fun y => ∑ i, Ric y (e i) (e i)) x w) :
    ∀ x ∈ U, fderiv ℝ f x = 0 := by
  intro x hx
  have h := einstein_sub_two_smul_fderiv_eq_zero e hU Ric f hEin hB x hx
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  exact (smul_eq_zero.mp h).resolve_left (by linarith)

/-- **Schur's theorem, Einstein form with constancy.** Under the hypotheses of
`einstein_fderiv_eq_zero`, if moreover `U` is preconnected (`hpc`) and `f` is differentiable on
`U` (`hf`), then `f` is constant on `U`: `df ≡ 0` on an open preconnected set
(`IsOpen.is_const_of_fderiv_eq_zero`). -/
theorem einstein_isConst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (hn : 3 ≤ Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (Ric : E → E → E → ℝ) (f : E → ℝ)
    (hEin : ∀ y ∈ U, ∀ v w : E, Ric y v w = f y * inner ℝ v w)
    (hB : ∀ x ∈ U, ∀ w : E, ∑ i, fderiv ℝ (fun y => Ric y (e i) w) x (e i) =
      (1 / 2 : ℝ) * fderiv ℝ (fun y => ∑ i, Ric y (e i) (e i)) x w)
    (hpc : IsPreconnected U) (hf : DifferentiableOn ℝ f U) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := fun _ hx _ hy =>
  hU.is_const_of_fderiv_eq_zero hpc hf
    (fun z hz => einstein_fderiv_eq_zero e hn hU Ric f hEin hB z hz) hx hy

/-- **Constancy given the Bianchi relation for `dk ⊗ R₀`** (the analytic core of Schur's
theorem in sectional-curvature form; not the full theorem). Let `dim E ≥ 3` (`hn`), `U`
open (`hU`) and preconnected (`hpc`), and `k` differentiable on `U` (`hk`). Suppose at each
`x ∈ U` the second Bianchi identity for `∇R = dk ⊗ R₀` holds on orthonormal triples:
`dk(W) R₀(V, X) X + dk(V) R₀(X, W) X + dk(X) R₀(W, V) X = 0`, with
`R₀(x, y) z = ⟨y, z⟩ x − ⟨x, z⟩ y` (`constCurvOperator 1`). Then `k` is constant on `U`.
Proof: `schur_pointwise` with `λ = dk(x)` gives `dk ≡ 0`; then constancy on a preconnected
open set. Still geometric work, not done here: passing from pointwise constant sectional
curvature to this relation, choosing a normal frame at each point, and global constancy on
the manifold. -/
theorem schur_isConst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : 3 ≤ Module.finrank ℝ E) {U : Set E} (hU : IsOpen U)
    (hpc : IsPreconnected U) (k : E → ℝ) (hk : DifferentiableOn ℝ k U)
    (h : ∀ x ∈ U, ∀ W V X : E, Orthonormal ℝ ![W, V, X] →
      fderiv ℝ k x W • constCurvOperator 1 V X X + fderiv ℝ k x V • constCurvOperator 1 X W X +
        fderiv ℝ k x X • constCurvOperator 1 W V X = 0) :
    ∀ x ∈ U, ∀ y ∈ U, k x = k y := fun _ hx _ hy =>
  hU.is_const_of_fderiv_eq_zero hpc hk
    (fun z hz => schur_pointwise hn (fderiv ℝ k z) (h z hz)) hx hy

end RicciFlow.Geometry.Curvature.SchurTheorem
