/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Product, chain and square-root rules for the flat Laplacian

Let `E` be a finite-dimensional real inner product space and let `Δ` be Mathlib's Laplacian
`InnerProductSpace.instLaplacian`: for `f : E → ℝ` and any orthonormal basis `e₁, …, eₙ` of `E`,
`Δ f x = ∑ᵢ D²f(x)(eᵢ, eᵢ)`, the trace of the second derivative. With this sign convention
`Δ ‖x‖² = 2n`, so `Δ` is the analyst's (nonpositive spectrum) Laplacian. Write `∇f x` for the
gradient (`gradient f x`, the vector with `⟪∇f x, v⟫ = Df(x) v`). For functions that are `C²`
near `x` we prove:

* (product rule) `Δ(fg) = f Δg + 2⟪∇f, ∇g⟫ + g Δf`;
* (chain rule) `Δ(φ ∘ f) = φ'(f) Δf + φ''(f) ‖∇f‖²` for `φ : ℝ → ℝ`;
* (square root) if `q x > 0`, then `Δ√q = Δq / (2√q) − ‖∇q‖² / (4 q^{3/2})`.

These are the identities used, in an orthonormal frame at a point, before the Bochner formula
and the Yau gradient estimate, and in the square-root step of the Laplacian comparison
(DG Stacks, `harmonic-functions/comparison.html#statement`, "Check the square root at the
contact point"; foundations `metric-and-connection/#bochner-calculation`).

The proofs are pointwise: the second derivative of `fg` (respectively `φ ∘ f`) in the
directions `v, w` is computed by differentiating the first-derivative formula, and the trace
over an orthonormal basis turns `∑ᵢ Df(eᵢ) Dg(eᵢ)` into `⟪∇f, ∇g⟫`.
-/

open Filter Topology Laplacian

namespace RicciFlow.Analysis.LaplacianRules

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian as the trace of the second derivative in any orthonormal basis `b`:
`Δ f x = ∑ᵢ D²f(x)(bᵢ, bᵢ)`, where `D²f(x) = fderiv ℝ (fderiv ℝ f) x`. No regularity is
needed: this is Mathlib's formula `laplacian_eq_iteratedFDeriv_orthonormalBasis` rewritten
with `iteratedFDeriv_two_apply`. -/
theorem laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp [iteratedFDeriv_two_apply]

/-- The directional derivative is the inner product with the gradient:
`Df(x) v = ⟪∇f x, v⟫`. This holds by the definition of `gradient` through the Riesz map,
with no differentiability hypothesis (both sides are `0` when `f` is not differentiable). -/
theorem fderiv_apply_eq_inner_gradient (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = inner ℝ (gradient f x) v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- Tracing a product of first derivatives over an orthonormal basis gives the inner product of
gradients: `∑ᵢ Df(x)(bᵢ) Dg(x)(bᵢ) = ⟪∇f x, ∇g x⟫` (Parseval). -/
theorem sum_fderiv_mul_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f g : E → ℝ) (x : E) :
    ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) = inner ℝ (gradient f x) (gradient g x) := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_apply_eq_inner_gradient f, fderiv_apply_eq_inner_gradient g,
    real_inner_comm (gradient g x) (b i)]

omit [FiniteDimensional ℝ E] in
/-- Second derivative of a product in the directions `v, w`:
`D²(fg)(v, w) = f D²g(v, w) + Df(v) Dg(w) + g D²f(v, w) + Dg(v) Df(w)`.
The `C²` hypotheses at `x` give differentiability of `f, g` on a neighbourhood of `x`, so that
`D(fg) = f Dg + g Df` near `x`, and differentiability of `Df, Dg` at `x`, so that this formula
can be differentiated once more. -/
theorem fderiv_fderiv_mul_apply {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x v w =
      f x * fderiv ℝ (fderiv ℝ g) x v w + fderiv ℝ f x v * fderiv ℝ g x w +
        (g x * fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ g x v * fderiv ℝ f x w) := by
  have hev : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_mul (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD : HasFDerivAt (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y)
      ((f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
        (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x))) x :=
    (hf1.hasFDerivAt.smul hg2.hasFDerivAt).add (hg1.hasFDerivAt.smul hf2.hasFDerivAt)
  rw [hev.fderiv_eq, hD.fderiv]
  simp

omit [FiniteDimensional ℝ E] in
/-- Second derivative of a composition with a real function in the directions `v, w`:
`D²(φ ∘ f)(v, w) = φ'(f) D²f(v, w) + φ''(f) Df(v) Df(w)`, with `φ' = deriv φ` and
`φ'' = deriv (deriv φ)`. The hypothesis `φ ∈ C²` at `f x` (with continuity of `f`) gives
`D(φ ∘ f) = φ'(f) Df` near `x` and differentiability of `φ'` at `f x`; `f ∈ C²` at `x` gives
differentiability of `Df` at `x`. -/
theorem fderiv_fderiv_comp_apply {φ : ℝ → ℝ} {f : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ (φ ∘ f)) x v w =
      deriv φ (f x) * fderiv ℝ (fderiv ℝ f) x v w +
        deriv (deriv φ) (f x) * (fderiv ℝ f x v * fderiv ℝ f x w) := by
  have hfc : ContinuousAt f x := hf.continuousAt
  have hφev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ (f y) :=
    hfc.eventually (hφ.eventually (by simp))
  have hev : fderiv ℝ (φ ∘ f) =ᶠ[𝓝 x] fun y => deriv φ (f y) • fderiv ℝ f y := by
    filter_upwards [hφev, hf.eventually (by simp)] with y hφy hfy
    exact ((hφy.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (hfy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ2 : DifferentiableAt ℝ (deriv φ) (f x) := by
    have h := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun y => deriv φ (f y)) (deriv (deriv φ) (f x) • fderiv ℝ f x) x :=
    hφ2.hasDerivAt.comp_hasFDerivAt x hf1.hasFDerivAt
  have hD : HasFDerivAt (fun y => deriv φ (f y) • fderiv ℝ f y)
      (deriv φ (f x) • fderiv ℝ (fderiv ℝ f) x +
        (deriv (deriv φ) (f x) • fderiv ℝ f x).smulRight (fderiv ℝ f x)) x :=
    hc.smul hf2.hasFDerivAt
  rw [hev.fderiv_eq, hD.fderiv]
  simp
  ring

/-- **Product rule for the Laplacian.** If `f` and `g` are `C²` at `x` (hence `C²` on a
neighbourhood of `x`), then
`Δ(fg)(x) = f(x) Δg(x) + 2⟪∇f(x), ∇g(x)⟫ + g(x) Δf(x)`.
Here `Δ` is Mathlib's Laplacian (trace of the Hessian, so `Δ‖x‖² = 2 dim E`) and `∇` is
`gradient`. The cross term `2⟪∇f, ∇g⟫` is the trace of `Df ⊗ Dg + Dg ⊗ Df`. This is the
identity used before the Bochner formula and the Yau gradient estimate, for example for
`Δ(u²)` and for products of a cutoff with a gradient quantity. -/
theorem laplacian_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y * g y) x =
      f x * Δ g x + 2 * inner ℝ (gradient f x) (gradient g x) + g x * Δ f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv_fderiv b, laplacian_eq_sum_fderiv_fderiv b g,
    laplacian_eq_sum_fderiv_fderiv b f, ← sum_fderiv_mul_fderiv b f g]
  simp_rw [fderiv_fderiv_mul_apply hf hg, Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Chain rule for the Laplacian.** If `φ : ℝ → ℝ` is `C²` at `f x` and `f` is `C²` at `x`,
then `Δ(φ ∘ f)(x) = φ'(f x) Δf(x) + φ''(f x) ‖∇f(x)‖²`, with `φ' = deriv φ`,
`φ'' = deriv (deriv φ)` and `∇f = gradient f`. The `C²` hypothesis on `φ` is only needed at
the single value `f x`. This is the identity used before the Bochner formula and the Yau
gradient estimate, for example for `Δ log u` (`φ = log`, `u > 0`) and `Δ u^p`. -/
theorem laplacian_comp {φ : ℝ → ℝ} {f : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) :
    Δ (φ ∘ f) x =
      deriv φ (f x) * Δ f x + deriv (deriv φ) (f x) * ‖gradient f x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv_fderiv b, laplacian_eq_sum_fderiv_fderiv b f,
    ← real_inner_self_eq_norm_sq, ← sum_fderiv_mul_fderiv b f f]
  simp_rw [fderiv_fderiv_comp_apply hφ hf, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Second derivative of the square root at a positive point:
`(√·)''(s) = −1 / (4 s^{3/2})`, written `−1 / (4 (√s)³)`. Positivity of `s` is used to have
`(√·)' = 1/(2√t)` on a neighbourhood of `s` and to divide by `√s`. -/
theorem deriv_deriv_sqrt {s : ℝ} (hs : 0 < s) :
    deriv (deriv (√·)) s = -1 / (4 * √s ^ 3) := by
  have hev : deriv (√·) =ᶠ[𝓝 s] fun t => (2 * √t)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [(Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv, one_div]
  have hsq : 0 < √s := Real.sqrt_pos.mpr hs
  have hD : HasDerivAt (fun t => (2 * √t)⁻¹) (-(2 * (1 / (2 * √s))) / (2 * √s) ^ 2) s :=
    (HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hs.ne')).inv (by positivity)
  rw [hev.deriv_eq, hD.deriv]
  field_simp
  ring

/-- **Laplacian of a square root.** If `q` is `C²` at `x` and `q x > 0`, then
`Δ√q(x) = Δq(x) / (2√(q x)) − ‖∇q(x)‖² / (4 q(x)^{3/2})`, where `q^{3/2}` is written
`(√q)³`. This is the chain rule `laplacian_comp` with `φ = √·`, `φ'(s) = 1/(2√s)` and
`φ''(s) = −1/(4 s^{3/2})`; positivity of `q x` makes `√·` smooth near `q x`. It is the
square-root step of the Laplacian comparison (`ρ = √q` with `q = d²`), used before the
Bochner and Yau gradient estimates. -/
theorem laplacian_sqrt {q : E → ℝ} {x : E} (hq : 0 < q x) (hq2 : ContDiffAt ℝ 2 q x) :
    Δ (fun y => √(q y)) x =
      Δ q x / (2 * √(q x)) - ‖gradient q x‖ ^ 2 / (4 * √(q x) ^ 3) := by
  have h := laplacian_comp (φ := (√·)) (Real.contDiffAt_sqrt hq.ne') hq2
  rw [deriv_deriv_sqrt hq, (Real.hasDerivAt_sqrt hq.ne').deriv] at h
  change Δ ((√·) ∘ q) x = _
  rw [h]
  ring

end RicciFlow.Analysis.LaplacianRules
