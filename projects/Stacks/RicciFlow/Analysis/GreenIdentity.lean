/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Green's identities on a Euclidean space, plain and weighted

Let `E` be a finite-dimensional real inner product space with its Lebesgue measure `volume`
(the Haar measure that gives the unit cube of an orthonormal basis volume one). For a
function `u : E → ℝ`, `∇u = gradient u` is the vector with `⟪∇u(x), y⟫ = Du(x)[y]`, and
`Δv = Laplacian.laplacian v` is Mathlib's Laplacian, which in any orthonormal basis
`e₁, …, eₙ` equals `∑ᵢ D²v(x)[eᵢ, eᵢ]`. The sign convention is the analyst's: `Δ` is the trace
of the Hessian, so `Δ(|x|²) = 2n`.

Let `u` be `C¹`, `v` be `C²`, and assume that `u` or `v` has compact support. Then:

* (first Green identity) `∫ ⟪∇u, ∇v⟫ = -∫ u Δv`;
* (weighted form) for `f` of class `C¹`,
  `∫ ⟪∇u, ∇v⟫ e^{-f} = -∫ u (Δv - ⟪∇f, ∇v⟫) e^{-f}`. Here `Δ_f v = Δv - ⟪∇f, ∇v⟫` is the
  drift Laplacian. The weighted formal adjoint `∇_f^*` of the gradient for `e^{-f} dx` sends a
  vector field `X` to `-div X + ⟪∇f, X⟫`, so `-Δ_f v = ∇_f^* ∇v`;
* (second Green identity) if both `u` and `v` are `C²`, `∫ u Δv = ∫ v Δu`, and likewise
  `∫ u Δ_f v e^{-f} = ∫ v Δ_f u e^{-f}`, so `Δ` and `Δ_f` are symmetric.

The case where only `u` is `C¹` and `v` has compact support is included: one function being
`C¹` is enough because only first derivatives of `u` occur. The weight needs only `f ∈ C¹`.

Sources: ricciflow.org, *metric-and-connection*, section "coordinate divergence", and
*ricci-solitons/drift-laplacian*, section "Green formula" (`#green-formula`).

**Proof.** Fix an orthonormal basis `e₁, …, eₙ` and write `∂ᵢ` for the derivative in direction
`eᵢ`. Then `⟪∇u, ∇v⟫ = ∑ᵢ ∂ᵢu ∂ᵢv` and `Δv = ∑ᵢ ∂ᵢ∂ᵢv`. For each `i`, one-dimensional
integration by parts (Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) gives
`∫ ∂ᵢu · wᵢ = -∫ u ∂ᵢwᵢ` for `wᵢ = ∂ᵢv`, respectively `wᵢ = e^{-f} ∂ᵢv`. (In the weighted
case the weight goes into `wᵢ`, not into `v`: replacing `v` by `v e^{-f}` would produce an extra
product term.) All products are
continuous, and each has compact support because `u` or `v` does (a derivative of a compactly
supported function is compactly supported), so all integrals are finite and the boundary terms
vanish. Summing over `i` gives the first identity; in the weighted case
`∂ᵢ(∂ᵢv e^{-f}) = (∂ᵢ∂ᵢv - ∂ᵢf ∂ᵢv) e^{-f}`, which sums to `(Δv - ⟪∇f, ∇v⟫) e^{-f}`.
The second identities follow by applying the first ones twice, with `u` and `v` exchanged,
and using the symmetry of `⟪·, ·⟫`.
-/

namespace RicciFlow.Analysis.GreenIdentity

open MeasureTheory InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The product `a b` of two continuous real functions is integrable for any measure that is
finite on compact sets, provided `a` or `b` has compact support: the product is then a
continuous function with compact support. -/
theorem integrable_mul_of_hasCompactSupport [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {a b : E → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hs : HasCompactSupport a ∨ HasCompactSupport b) :
    Integrable (fun x ↦ a x * b x) μ := by
  refine (ha.mul hb).integrable_of_hasCompactSupport ?_
  rcases hs with h | h
  · exact h.mul_right
  · exact h.mul_left

/-- Integration by parts in one direction `e`: for `C¹` functions `u, w` on `E`, one of which
has compact support, and any additive Haar measure `μ` (for example `volume`),
`∫ ∂ₑu · w dμ = -∫ u · ∂ₑw dμ`, where `∂ₑu(x) = Du(x)[e]`. Compact support of `u` or `w`
makes all three products `∂ₑu · w`, `u · ∂ₑw`, `u · w` integrable; the `C¹` hypotheses give
differentiability and continuity of the derivatives. -/
theorem integral_fderiv_mul_eq_neg [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u w : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport u ∨ HasCompactSupport w) (e : E) :
    ∫ x, fderiv ℝ u x e * w x ∂μ = -∫ x, u x * fderiv ℝ w x e ∂μ := by
  have hu' : Continuous fun x ↦ fderiv ℝ u x e :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' : Continuous fun x ↦ fderiv ℝ w x e :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : HasCompactSupport (fun x ↦ fderiv ℝ u x e) ∨ HasCompactSupport w :=
    hs.imp (fun h ↦ h.fderiv_apply ℝ e) id
  have hs'' : HasCompactSupport u ∨ HasCompactSupport (fun x ↦ fderiv ℝ w x e) :=
    hs.imp id (fun h ↦ h.fderiv_apply ℝ e)
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_hasCompactSupport hu' hw.continuous hs')
    (integrable_mul_of_hasCompactSupport hu.continuous hw' hs'')
    (integrable_mul_of_hasCompactSupport hu.continuous hw.continuous hs)
    (fun x _ ↦ hu.differentiable one_ne_zero x) (fun x _ ↦ hw.differentiable one_ne_zero x),
    neg_neg]

/-- Integration by parts in divergence form. Given finitely many directions `eᵢ` and `C¹`
functions `wᵢ` (the components of a vector field `W = ∑ᵢ wᵢ eᵢ` when `eᵢ` is orthonormal), and a
`C¹` function `u`, with `u` compactly supported or every `wᵢ` compactly supported,
`∫ ∑ᵢ ∂ᵢu · wᵢ dμ = -∫ u ∑ᵢ ∂ᵢwᵢ dμ`, where `∂ᵢ` is the derivative in direction `eᵢ`. This is
`∫ ⟪∇u, W⟫ = -∫ u div W`, obtained by summing `integral_fderiv_mul_eq_neg` over `i`. -/
theorem integral_sum_fderiv_mul_eq_neg [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*}
    [Fintype ι] {u : E → ℝ} {w : ι → E → ℝ} (e : ι → E)
    (hu : ContDiff ℝ 1 u) (hw : ∀ i, ContDiff ℝ 1 (w i))
    (hs : HasCompactSupport u ∨ ∀ i, HasCompactSupport (w i)) :
    ∫ x, ∑ i, fderiv ℝ u x (e i) * w i x ∂μ =
      -∫ x, u x * ∑ i, fderiv ℝ (w i) x (e i) ∂μ := by
  have hsi : ∀ i, HasCompactSupport u ∨ HasCompactSupport (w i) :=
    fun i ↦ hs.imp id (fun h ↦ h i)
  have hu' : ∀ i, Continuous fun x ↦ fderiv ℝ u x (e i) := fun i ↦
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' : ∀ i, Continuous fun x ↦ fderiv ℝ (w i) x (e i) := fun i ↦
    ((hw i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [integral_finsetSum _ (fun i _ ↦ integrable_mul_of_hasCompactSupport (hu' i)
    (hw i).continuous ((hsi i).imp (fun h ↦ h.fderiv_apply ℝ (e i)) id))]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_mul_of_hasCompactSupport hu.continuous
    (hw' i) ((hsi i).imp id (fun h ↦ h.fderiv_apply ℝ (e i))))]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_fderiv_mul_eq_neg hu (hw i) (hsi i) (e i)

/-- In an orthonormal basis `bᵢ`, the inner product of two gradients is the sum of products of
directional derivatives: `⟪∇u(x), ∇v(x)⟫ = ∑ᵢ Du(x)[bᵢ] Dv(x)[bᵢ]`. No differentiability is
needed: if `u` is not differentiable at `x`, both sides use the junk value `0`. -/
theorem inner_gradient_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u v : E → ℝ) (x : E) :
    inner ℝ (gradient u x) (gradient v x) = ∑ i, fderiv ℝ u x (b i) * fderiv ℝ v x (b i) := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_gradient_left, real_inner_comm, inner_gradient_left]

/-- In an orthonormal basis `bᵢ`, the Laplacian of a `C²` function is the sum of iterated
directional derivatives: `Δv(x) = ∑ᵢ ∂ᵢ(∂ᵢv)(x)`, where `∂ᵢv(y) = Dv(y)[bᵢ]`. The `C²`
hypothesis makes `Dv` differentiable, so that this iterated derivative equals the second
derivative `D²v(x)[bᵢ, bᵢ]` used by Mathlib's `laplacian_eq_iteratedFDeriv_orthonormalBasis`. -/
theorem laplacian_eq_sum_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    Δ v x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- **First Green identity.** On a finite-dimensional real inner product space with Lebesgue
measure, let `u` be `C¹` and `v` be `C²`, and suppose `u` or `v` has compact support. Then
`∫ ⟪∇u, ∇v⟫ = -∫ u Δv`, where `Δ` is the trace of the Hessian (so `Δ ≥ 0` on convex
functions and `-Δ` is the nonnegative operator). Compact support kills the boundary terms
and makes every integral finite; `v ∈ C²` is needed for `Δv` to be the divergence of `∇v`. -/
theorem first_identity [MeasurableSpace E] [BorelSpace E] {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, inner ℝ (gradient u x) (gradient v x) = -∫ x, u x * Δ v x := by
  let b := stdOrthonormalBasis ℝ E
  have hw : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (b i)) := fun i ↦
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have key := integral_sum_fderiv_mul_eq_neg (μ := volume)
    (w := fun i y ↦ fderiv ℝ v y (b i)) b hu hw (hs.imp id fun h i ↦ h.fderiv_apply ℝ (b i))
  simp only [inner_gradient_eq_sum b, laplacian_eq_sum_fderiv b hv]
  exact key

/-- **Weighted first Green identity.** On a finite-dimensional real inner product space with
Lebesgue measure, let `u ∈ C¹`, `v ∈ C²`, `f ∈ C¹`, and suppose `u` or `v` has compact support.
Then `∫ ⟪∇u, ∇v⟫ e^{-f} = -∫ u (Δv - ⟪∇f, ∇v⟫) e^{-f}`.

In words: let `∇_f^*` be the formal adjoint of the gradient for the weighted measure
`e^{-f} dx`. It sends a vector field `X` to `-div X + ⟪∇f, X⟫`. So the drift Laplacian
`Δ_f v = Δv - ⟪∇f, ∇v⟫` satisfies `-Δ_f v = ∇_f^* ∇v`, and the identity reads
`∫ ⟪∇u, ∇v⟫ e^{-f} = ∫ u (∇_f^* ∇v) e^{-f}`.

The proof pairs `∂ᵢu` with `wᵢ = e^{-f} ∂ᵢv` in the directional integration by parts
`∫ ∂ᵢu · wᵢ = -∫ u ∂ᵢwᵢ`, and `∂ᵢwᵢ = (∂ᵢ∂ᵢv - ∂ᵢf ∂ᵢv) e^{-f}`. This uses only `u, f ∈ C¹`
and `v ∈ C²`. The weight is not assumed integrable; compact support of `u` or `v` makes every
integrand continuous with compact support. Without compact support, integrability of the two
final integrands alone would not suffice: one needs, for example, integrability of each of
`∂ᵢu · wᵢ`, `u ∂ᵢwᵢ` and `u wᵢ`. -/
theorem weighted_first_identity [MeasurableSpace E] [BorelSpace E] {u v f : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, inner ℝ (gradient u x) (gradient v x) * Real.exp (-f x) =
      -∫ x, u x * (Δ v x - inner ℝ (gradient f x) (gradient v x)) * Real.exp (-f x) := by
  let b := stdOrthonormalBasis ℝ E
  have hw0 : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (b i)) := fun i ↦
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let w : Fin (Module.finrank ℝ E) → E → ℝ := fun i y ↦ fderiv ℝ v y (b i) * Real.exp (-f y)
  have hw : ∀ i, ContDiff ℝ 1 (w i) := fun i ↦ (hw0 i).mul hf.neg.exp
  have hws : HasCompactSupport u ∨ ∀ i, HasCompactSupport (w i) :=
    hs.imp id fun h i ↦ (h.fderiv_apply ℝ (b i)).mul_right
  have hderiv : ∀ i x, fderiv ℝ (w i) x (b i) =
      fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) * Real.exp (-f x) -
        fderiv ℝ f x (b i) * fderiv ℝ v x (b i) * Real.exp (-f x) := by
    intro i x
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ v y (b i))
        (fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x) x :=
      ((hw0 i).differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ Real.exp (-f y)) (Real.exp (-f x) • -fderiv ℝ f x) x :=
      ((hf.differentiable one_ne_zero x).hasFDerivAt.neg).exp
    rw [show w i = (fun y ↦ fderiv ℝ v y (b i)) * fun y ↦ Real.exp (-f y) from rfl,
      (h1.mul h2).fderiv]
    simp
    ring
  have key := integral_sum_fderiv_mul_eq_neg (μ := volume) b hu hw hws
  have hL : ∀ x, inner ℝ (gradient u x) (gradient v x) * Real.exp (-f x) =
      ∑ i, fderiv ℝ u x (b i) * w i x := by
    intro x
    rw [inner_gradient_eq_sum b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w]
    ring
  have hR : ∀ x, u x * (Δ v x - inner ℝ (gradient f x) (gradient v x)) * Real.exp (-f x) =
      u x * ∑ i, fderiv ℝ (w i) x (b i) := by
    intro x
    simp only [hderiv, Finset.sum_sub_distrib, ← Finset.sum_mul, laplacian_eq_sum_fderiv b hv,
      inner_gradient_eq_sum b f v]
    ring
  simp only [hL, hR]
  exact key

/-- **Second Green identity.** On a finite-dimensional real inner product space with Lebesgue
measure, if `u` and `v` are `C²` and one of them has compact support, then
`∫ u Δv = ∫ v Δu`: the Laplacian is symmetric on such pairs. Both functions must be `C²`
because each appears under `Δ`. -/
theorem second_identity [MeasurableSpace E] [BorelSpace E] {u v : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, u x * Δ v x = ∫ x, v x * Δ u x := by
  have h1 := first_identity (hu.of_le (by norm_num)) hv hs
  have h2 := first_identity (hv.of_le (by norm_num)) hu hs.symm
  have hc : (fun x ↦ inner ℝ (gradient v x) (gradient u x)) =
      fun x ↦ inner ℝ (gradient u x) (gradient v x) :=
    funext fun x ↦ real_inner_comm _ _
  rw [hc] at h2
  linarith

/-- **Weighted second Green identity.** On a finite-dimensional real inner product space with
Lebesgue measure, if `u, v ∈ C²`, `f ∈ C¹`, and `u` or `v` has compact support, then
`∫ u (Δv - ⟪∇f, ∇v⟫) e^{-f} = ∫ v (Δu - ⟪∇f, ∇u⟫) e^{-f}`: the drift Laplacian
`Δ_f = Δ - ⟪∇f, ∇·⟫` is symmetric with respect to the measure `e^{-f} dx`. -/
theorem weighted_second_identity [MeasurableSpace E] [BorelSpace E] {u v f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, u x * (Δ v x - inner ℝ (gradient f x) (gradient v x)) * Real.exp (-f x) =
      ∫ x, v x * (Δ u x - inner ℝ (gradient f x) (gradient u x)) * Real.exp (-f x) := by
  have h1 := weighted_first_identity (hu.of_le (by norm_num)) hv hf hs
  have h2 := weighted_first_identity (hv.of_le (by norm_num)) hu hf hs.symm
  have hc : (fun x ↦ inner ℝ (gradient v x) (gradient u x) * Real.exp (-f x)) =
      fun x ↦ inner ℝ (gradient u x) (gradient v x) * Real.exp (-f x) :=
    funext fun x ↦ by rw [real_inner_comm]
  rw [hc] at h2
  linarith

end RicciFlow.Analysis.GreenIdentity
