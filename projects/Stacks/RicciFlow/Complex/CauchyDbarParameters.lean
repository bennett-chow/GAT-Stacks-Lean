/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.CauchyTransformDbar

/-! # The Cauchy transform with parameters

Source: `complex-geometry/foundations/local-dolbeault-lemma.html`, sections `#cauchy-transform` and
`#differentiate`, used in the induction on the number of variables.

Let `P` be a real normed space of parameters (in the local Dolbeault lemma in `n` variables,
`P = ℂⁿ⁻¹` holds the remaining variables) and let `f : P → ℂ → ℂ`, `(p, ζ) ↦ f p ζ`, be a
function on `P × ℂ` with compact support. Put
`u(p, z) = ∫ f(p, z - η) / η dA(η)`,
which is `π` times the Cauchy transform `(1/π) ∫ f(p, ζ) / (z - ζ) dA(ζ)` in the variable `z`,
taken separately for each parameter `p` (substitute `η = z - ζ`).

* `contDiff_integral_div_param`: if `f` is `Cⁿ` jointly in `(p, ζ)` over `ℝ`, then `u` is `Cⁿ`
  jointly in `(p, z)`. In particular a smooth `f` gives a smooth `u`.
* `fderiv_param_integral_div`: if `f` is `C¹`, then `u` is differentiable in `p` and the
  derivative in a parameter direction `v` passes under the integral sign:
  `D_p u(p, z) v = ∫ D_p f(p, z - η) v / η dA(η)`.
* `dbar_param_integral_div`: for `P = ℂ` with coordinate `w`, the barred derivative
  `∂̄_w = ½ (∂_{Re w} + i ∂_{Im w})` commutes with the Cauchy transform in `z`:
  `∂̄_w u(w, z) = ∫ (∂̄_w f)(w, z - η) / η dA(η)`.

Together with `CauchyTransformDbar.dbar_integral_div`, which gives `∂̄_z u = π f`, this is
the induction step of the local Dolbeault lemma: if `f` is `∂̄_w`-closed, so is `u`.

The parameter only enters the smooth factor `f(p, z - η)`; the kernel `1/η` is locally
integrable (`CauchyTransform.locallyIntegrable_inv`). So `u` is a convolution in `z` with a
parameter, and Mathlib's `contDiffOn_convolution_right_with_param` and
`hasFDerivAt_convolution_right_with_param` apply. Their hypothesis is that the support in the
second variable stays in one compact set `k` for all parameters; we take for `k` the projection
of the (compact) support of `f` to `ℂ`.
-/

namespace RicciFlow.Complex.CauchyDbarParameters

open MeasureTheory Set
open RicciFlow.Complex.CauchyTransform

/-- Every slice `x ↦ F (p, x)` of `F : Q × ℂ → E` vanishes outside one set, the projection to
`ℂ` of the closed support of `F`; this set is compact when `F` has compact support. -/
theorem slice_eq_zero {Q E : Type*} [TopologicalSpace Q] [Zero E] (F : Q × ℂ → E) (p : Q)
    (x : ℂ) (hx : x ∉ Prod.snd '' tsupport F) : F (p, x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx ⟨(p, x), h, rfl⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Joint smoothness of the Cauchy transform in parameters.** If `f : P → ℂ → ℂ` is `Cⁿ` over
`ℝ` as a function of `(p, ζ)` and has compact support on `P × ℂ`, then
`u(p, z) = ∫ f(p, z - η) / η dA(η)` is `Cⁿ` in `(p, z)`. Compact support gives one compact
`k ⊆ ℂ` containing every slice support, which is what differentiation under the integral sign
with a parameter needs; `Cⁿ` is used for the `n` derivatives. -/
theorem contDiff_integral_div_param (f : P → ℂ → ℂ) {n : ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hcs : HasCompactSupport (Function.uncurry f)) :
    ContDiff ℝ n (fun q : P × ℂ => ∫ η : ℂ, f q.1 (q.2 - η) / η) := by
  have hk : IsCompact (Prod.snd '' tsupport (Function.uncurry f)) := hcs.image continuous_snd
  have h := contDiffOn_convolution_right_with_param (μ := volume) (𝕜 := ℝ)
    (ContinuousLinearMap.mul ℝ ℂ) (f := fun η : ℂ => η⁻¹) (g := f) isOpen_univ hk
    (fun p x _ hx => slice_eq_zero (Function.uncurry f) p x hx) locallyIntegrable_inv
    hf.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h
  convert h using 1
  funext q
  exact integral_div_eq_convolution (f q.1) q.2

/-- The partial derivative of `f` in the parameter, at `(p, x)` in the direction `v`, is the
full derivative of `(p, ζ) ↦ f p ζ` applied to `(v, 0)`. Differentiability of `f` at `(p, x)`
is what makes the chain rule apply. -/
theorem fderiv_slice (f : P → ℂ → ℂ) (p : P) (x : ℂ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, x)) (v : P) :
    fderiv ℝ (fun p' : P => f p' x) p v = fderiv ℝ (Function.uncurry f) (p, x) (v, 0) := by
  have h : HasFDerivAt (fun p' : P => f p' x)
      ((fderiv ℝ (Function.uncurry f) (p, x)).comp (ContinuousLinearMap.inl ℝ P ℂ)) p :=
    hf.hasFDerivAt.comp (f := fun e : P => (e, x)) p (hasFDerivAt_prodMk_left p x)
  rw [h.fderiv]
  rfl

/-- If `f` has compact support on `P × ℂ`, then for each parameter `p` the slice
`x ↦ Df(p, x)` of its derivative has compact support in `ℂ`: it vanishes off the projection of
the compact support of `Df`. -/
theorem hasCompactSupport_fderiv_slice (f : P → ℂ → ℂ)
    (hcs : HasCompactSupport (Function.uncurry f)) (p : P) :
    HasCompactSupport (fun x : ℂ => fderiv ℝ (Function.uncurry f) (p, x)) :=
  HasCompactSupport.intro ((hcs.fderiv (𝕜 := ℝ)).image continuous_snd)
    fun x hx => slice_eq_zero (fderiv ℝ (Function.uncurry f)) p x hx

/-- The integrand of the differentiated Cauchy transform is integrable: for `f` `C¹` with
compact support, `η ↦ D_p f(p, z - η) v / η` is integrable. The factor `D_p f(p, z - ·) v` is
continuous (`C¹`) with compact support, and `1/η` is locally integrable. -/
theorem integrable_fderiv_param (f : P → ℂ → ℂ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hcs : HasCompactSupport (Function.uncurry f)) (p : P) (z : ℂ) (v : P) :
    Integrable (fun η : ℂ => fderiv ℝ (fun p' : P => f p' (z - η)) p v / η) := by
  have hgc : HasCompactSupport (fun x : ℂ => fderiv ℝ (Function.uncurry f) (p, x) (v, 0)) :=
    (hasCompactSupport_fderiv_slice f hcs p).mono fun x hx h => hx (by simp [h])
  have hcont : Continuous (fun x : ℂ => fderiv ℝ (Function.uncurry f) (p, x) (v, 0)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right p)).clm_apply
      continuous_const
  have h := hgc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_inv
    hcont z
  have e : (fun η : ℂ => fderiv ℝ (fun p' : P => f p' (z - η)) p v / η) =
      fun η : ℂ => (ContinuousLinearMap.mul ℝ ℂ) η⁻¹
        (fderiv ℝ (Function.uncurry f) (p, z - η) (v, 0)) := by
    funext η
    rw [fderiv_slice f p (z - η) ((hf.differentiable one_ne_zero) _) v,
      ContinuousLinearMap.mul_apply', div_eq_inv_mul]
  rw [e]
  exact h

/-- **Differentiating the Cauchy transform in a parameter.** If `f : P → ℂ → ℂ` is `C¹` over `ℝ`
in `(p, ζ)` with compact support, then `p ↦ u(p, z) = ∫ f(p, z - η) / η dA(η)` is
differentiable and `D_p u(p, z) v = ∫ D_p f(p, z - η) v / η dA(η)` for every direction `v`.
`C¹` bounds the derivative uniformly; compact support keeps all slices in one compact set. -/
theorem fderiv_param_integral_div (f : P → ℂ → ℂ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hcs : HasCompactSupport (Function.uncurry f)) (p : P) (z : ℂ) (v : P) :
    DifferentiableAt ℝ (fun p' : P => ∫ η : ℂ, f p' (z - η) / η) p ∧
      fderiv ℝ (fun p' : P => ∫ η : ℂ, f p' (z - η) / η) p v =
        ∫ η : ℂ, fderiv ℝ (fun p' : P => f p' (z - η)) p v / η := by
  set L := ContinuousLinearMap.mul ℝ ℂ
  have hk : IsCompact (Prod.snd '' tsupport (Function.uncurry f)) := hcs.image continuous_snd
  have hD := hasFDerivAt_convolution_right_with_param (μ := volume) (𝕜 := ℝ) L
    (f := fun η : ℂ => η⁻¹) (g := f) isOpen_univ hk
    (fun p x _ hx => slice_eq_zero (Function.uncurry f) p x hx) locallyIntegrable_inv
    hf.contDiffOn (p, z) (mem_univ p)
  have hu : (fun p' : P => ∫ η : ℂ, f p' (z - η) / η) =
      (fun q : P × ℂ => convolution (fun η : ℂ => η⁻¹) (f q.1) L volume q.2) ∘
        fun p' : P => (p', z) := by
    funext p'
    exact integral_div_eq_convolution (f p') z
  have hD' := hD.comp (f := fun e : P => (e, z)) p (hasFDerivAt_prodMk_left p z)
  rw [hu]
  refine ⟨hD'.differentiableAt, ?_⟩
  rw [hD'.fderiv, ContinuousLinearMap.comp_apply, convolution_def]
  have hint : Integrable (fun η : ℂ =>
      (L.precompR (P × ℂ)) η⁻¹ (fderiv ℝ (Function.uncurry f) (p, z - η))) volume :=
    (hasCompactSupport_fderiv_slice f hcs p).convolutionExists_right (L.precompR (P × ℂ))
      locallyIntegrable_inv ((hf.continuous_fderiv one_ne_zero).comp
        (Continuous.prodMk_right p)) z
  refine (ContinuousLinearMap.integral_apply hint _).trans ?_
  congr 1
  funext η
  rw [fderiv_slice f p (z - η) ((hf.differentiable one_ne_zero) _) v]
  simp [L, ContinuousLinearMap.precompR, div_eq_inv_mul]

/-- **`∂̄` in a parameter commutes with the Cauchy transform.** Let `f : ℂ → ℂ → ℂ`,
`(w, ζ) ↦ f w ζ`, be `C¹` over `ℝ` with compact support on `ℂ × ℂ`, and
`u(w, z) = ∫ f(w, z - η) / η dA(η)`. With `∂̄_w = ½ (∂_{Re w} + i ∂_{Im w})`, written in Lean as
`½ (D_w(·) 1 + i D_w(·) i)`, we get `∂̄_w u(w, z) = ∫ (∂̄_w f)(w, z - η) / η dA(η)`.
Both real directions `1` and `i` come from `fderiv_param_integral_div` (which uses `C¹` and
compact support); the integrals may be combined because each integrand is integrable. -/
theorem dbar_param_integral_div (f : ℂ → ℂ → ℂ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hcs : HasCompactSupport (Function.uncurry f)) (w z : ℂ) :
    (1 / 2 : ℂ) * (fderiv ℝ (fun w' : ℂ => ∫ η : ℂ, f w' (z - η) / η) w 1 +
        Complex.I * fderiv ℝ (fun w' : ℂ => ∫ η : ℂ, f w' (z - η) / η) w Complex.I) =
      ∫ η : ℂ, (1 / 2 : ℂ) * (fderiv ℝ (fun w' : ℂ => f w' (z - η)) w 1 +
        Complex.I * fderiv ℝ (fun w' : ℂ => f w' (z - η)) w Complex.I) / η := by
  rw [(fderiv_param_integral_div f hf hcs w z 1).2,
    (fderiv_param_integral_div f hf hcs w z Complex.I).2]
  have e : (fun η : ℂ => (1 / 2 : ℂ) * (fderiv ℝ (fun w' : ℂ => f w' (z - η)) w 1 +
        Complex.I * fderiv ℝ (fun w' : ℂ => f w' (z - η)) w Complex.I) / η) =
      fun η : ℂ => (1 / 2 : ℂ) * (fderiv ℝ (fun w' : ℂ => f w' (z - η)) w 1 / η) +
        (1 / 2 * Complex.I) * (fderiv ℝ (fun w' : ℂ => f w' (z - η)) w Complex.I / η) := by
    funext η
    ring
  rw [e, integral_add ((integrable_fderiv_param f hf hcs w z 1).const_mul _)
    ((integrable_fderiv_param f hf hcs w z Complex.I).const_mul _), integral_const_mul,
    integral_const_mul]
  ring

end RicciFlow.Complex.CauchyDbarParameters
