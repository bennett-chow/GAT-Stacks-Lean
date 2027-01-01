/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Wirtinger derivatives and the complex Hessian

Write `z = x + iy` and let `D f(z) = fderiv ℝ f z` be the real derivative of `f : ℂ → ℂ`, an
`ℝ`-linear map `ℂ → ℂ`; thus `∂_x f = D f(z) 1` and `∂_y f = D f(z) i`. The *Wirtinger
derivatives* are

* `∂f/∂z = ½ (∂_x f − i ∂_y f)` (`dz`), and
* `∂f/∂z̄ = ½ (∂_x f + i ∂_y f)` (`dzbar`).

The factor `½` makes `∂z/∂z = 1`, `∂z̄/∂z = 0`, `∂z/∂z̄ = 0` and `∂z̄/∂z̄ = 1`. We prove:

* `fderiv_apply_eq_dz_add_dzbar`: `D f(z) h = (∂f/∂z) h + (∂f/∂z̄) h̄` for every `h ∈ ℂ`.
* `differentiableAt_complex_iff_dzbar_eq_zero` (Cauchy–Riemann): `f` is complex
  differentiable at `z` iff it is real differentiable there and `∂f/∂z̄ = 0`;
  `dz_eq_deriv`: then `∂f/∂z = f'(z)`.
* `dzbar_conj`: `∂(f̄)/∂z̄ = conj (∂f/∂z)`.
* `laplacian_eq_four_mul_dz_dzbar` and `laplacian_real_eq_four_mul_dz_dzbar`: for `C²` functions,
  `Δ f = ∂²f/∂x² + ∂²f/∂y² = 4 ∂²f/∂z∂z̄`.

In several variables, on a complex normed space `E`, the directional operators
`∂_v f = ½ (D f(v) − i D f(i v))` and `∂̄_v f = ½ (D f(v) + i D f(i v))` give the *complex
Hessian* `H(u)(v, w) = ∂_v ∂̄_w u` (`complexHessian`); in coordinates on `ℂⁿ` it is the matrix
`u_{j k̄} = ∂²u/∂z_j ∂z̄_k`. For a real `C²` function `u` we prove that `H` is Hermitian
(`complexHessian_conj_symm`, `complexHessian_isHermitian`) and that its quadratic form is
`H(u)(v, v) = ¼ (D²u(v, v) + D²u(i v, i v))` (`complexHessian_self`). This is the
normalization in which `H(u)(1, 1) = ¼ Δu` on `ℂ`. With the book's convention,
`i ∂∂̄ |z|² = i dz ∧ dz̄ = 2 dx ∧ dy`, so the Euclidean potential is `|z|² / 2`
(`Δ(|z|²/2) = 2`, `H(|z|²/2)(1, 1) = ½`); this differential-form calculation is not checked in
Lean.

Sources: Differential Geometry Stacks Project, *complex geometry*: the pages
`foundations/exterior-derivative`, `local-dolbeault-lemma` (`∂_z̄ = (∂_x + i ∂_y)/2`) and
`kahler-geometry/kahler-potentials` (the complex Hessian). The Cauchy–Riemann equations are
Mathlib's `differentiableAt_complex_iff_differentiableAt_real`; the symmetry of second
derivatives is Mathlib's `ContDiffAt.isSymmSndFDerivAt`.
-/

namespace RicciFlow.Complex.Wirtinger

/-- The Wirtinger derivative `∂f/∂z (z) = ½ (∂_x f − i ∂_y f)`, where `∂_x f = D f(z) 1` and
`∂_y f = D f(z) i` are the real partial derivatives. If `f` is not real differentiable at `z`,
Mathlib's `fderiv` is `0` and so is this value. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

/-- The Wirtinger derivative `∂f/∂z̄ (z) = ½ (∂_x f + i ∂_y f)`, with the same conventions as
`dz`. If `f` is real differentiable at `z`, it vanishes exactly when the Cauchy–Riemann
equations hold at `z`. If not, it is `0` by the convention for `fderiv`, with no Cauchy–Riemann
meaning. -/
noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The holomorphic directional derivative `∂_v f(x) = ½ (D f(x) v − i D f(x)(i v))` of
`f : E → ℂ` on a complex normed space `E`. It is complex linear in `v`; on `E = ℂ` with `v = 1`
it is `dz`. -/
noncomputable def partialZ (f : E → ℂ) (v : E) (x : E) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x v - Complex.I * fderiv ℝ f x (Complex.I • v))

/-- The antiholomorphic directional derivative `∂̄_v f(x) = ½ (D f(x) v + i D f(x)(i v))`.
It is conjugate linear in `v`; on `E = ℂ` with `v = 1` it is `dzbar`. -/
noncomputable def partialZbar (f : E → ℂ) (v : E) (x : E) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x v + Complex.I * fderiv ℝ f x (Complex.I • v))

/-- The complex Hessian `H(f)(x)(v, w) = ∂_v ∂̄_w f (x)`: first the antiholomorphic derivative
in direction `w`, then the holomorphic derivative in direction `v`. On `ℂⁿ` with standard basis
vectors `e_j`, `H(f)(x)(e_j, e_k) = ∂²f/∂z_j ∂z̄_k`. With this normalization, for a real
function `f` that is `C²` at `x`, `H(f)(x)(v, v) = ¼ (D²f(v, v) + D²f(i v, i v))` (see
`complexHessian_self`). -/
noncomputable def complexHessian (f : E → ℂ) (x v w : E) : ℂ :=
  partialZ (partialZbar f w) v x

end Directional

/-- The real derivative splits into its complex linear and conjugate linear parts:
`D f(z) h = (∂f/∂z) h + (∂f/∂z̄) h̄`. No differentiability hypothesis is needed: the identity
holds for every real linear map, in particular for `fderiv ℝ f z`. -/
theorem fderiv_apply_eq_dz_add_dzbar (f : ℂ → ℂ) (z h : ℂ) :
    fderiv ℝ f z h = dz f z * h + dzbar f z * (starRingEnd ℂ) h := by
  have hh : h = (h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  have hL : fderiv ℝ f z h =
      (h.re : ℂ) * fderiv ℝ f z 1 + (h.im : ℂ) * fderiv ℝ f z Complex.I := by
    conv_lhs => rw [hh]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hc : (starRingEnd ℂ) h = h.re - h.im * Complex.I := by
    apply Complex.ext <;> simp
  have hh' : h = h.re + h.im * Complex.I := (Complex.re_add_im h).symm
  rw [hL, dz, dzbar, hc]
  linear_combination (-(1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)) * hh'
    + ((h.im : ℂ) * fderiv ℝ f z Complex.I) * Complex.I_sq

/-- `∂f/∂z̄ = 0` is the Cauchy–Riemann equation `∂_y f = i ∂_x f`. -/
theorem dzbar_eq_zero_iff (f : ℂ → ℂ) (z : ℂ) :
    dzbar f z = 0 ↔ fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
  rw [dzbar]
  constructor
  · intro h
    linear_combination (-2 * Complex.I) * h + fderiv ℝ f z Complex.I * Complex.I_sq
  · intro h
    linear_combination (1 / 2 * Complex.I) * h + (1 / 2 * fderiv ℝ f z 1) * Complex.I_sq

/-- **Cauchy–Riemann in Wirtinger form.** `f` is complex differentiable at `z` if and only if it
is real differentiable at `z` and `∂f/∂z̄ = 0` there. The real differentiability is needed:
a function that is not real differentiable has `fderiv = 0`, hence `∂f/∂z̄ = 0`. -/
theorem differentiableAt_complex_iff_dzbar_eq_zero {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dzbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, dzbar_eq_zero_iff, smul_eq_mul]

/-- For a complex differentiable `f`, the Wirtinger derivative `∂f/∂z` is the complex
derivative `f'(z)`. -/
theorem dz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz f z = deriv f z := by
  obtain ⟨h₁, h₂⟩ := differentiableAt_complex_iff_differentiableAt_real.1 hf
  rw [complexOfReal_deriv h₁ h₂, dz]
  rw [smul_eq_mul] at h₂
  linear_combination (-(1 / 2) * Complex.I) * h₂ + (-(1 / 2) * fderiv ℝ f z 1) * Complex.I_sq

/-- Conjugation exchanges the Wirtinger derivatives: `∂(f̄)/∂z̄ = conj (∂f/∂z)`. This holds
without hypotheses, since conjugation is a real linear isomorphism. -/
theorem dzbar_conj (f : ℂ → ℂ) (z : ℂ) :
    dzbar (fun w => (starRingEnd ℂ) (f w)) z = (starRingEnd ℂ) (dz f z) := by
  have hD : fderiv ℝ (fun w => (starRingEnd ℂ) (f w)) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    Complex.conjCLE.comp_fderiv (f := f)
  rw [dzbar, dz, hD]
  simp [map_mul, map_sub, map_ofNat]

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex Hessian in terms of the real second derivative `B = D²f(x)`:
`H(f)(x)(v, w) = ¼ (B(v, w) + B(i v, i w) + i (B(v, i w) − B(i v, w)))`. Here `B(a, b)` means
`fderiv ℝ (fderiv ℝ f) x a b`. The `C²` hypothesis makes `D f` differentiable at `x`. -/
theorem complexHessian_eq {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    complexHessian f x v w = (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ f) x v w
      + fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • w)
      + Complex.I * (fderiv ℝ (fderiv ℝ f) x v (Complex.I • w)
        - fderiv ℝ (fderiv ℝ f) x (Complex.I • v) w)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hB : ∀ u : E, HasFDerivAt (fun y => fderiv ℝ f y u)
      ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    fun u => (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x hD.hasFDerivAt
  have hG := ((hB w).add ((hB (Complex.I • w)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hG' : HasFDerivAt (partialZbar f w) _ x := hG
  rw [complexHessian, partialZ, hG'.fderiv]
  simp
  linear_combination
    (-(1 / 4 : ℂ) * fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • w)) * Complex.I_sq

/-- For real `u` of class `C²`, the second derivative of `u` viewed as a complex function is
the real second derivative, cast to `ℂ`. -/
theorem complexHessian_ofReal_eq {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (h k : E) :
    fderiv ℝ (fderiv ℝ fun y => (u y : ℂ)) x h k = (fderiv ℝ (fderiv ℝ u) x h k : ℂ) := by
  have h2 := Complex.ofRealCLM.iteratedFDeriv_comp_left hu (i := 2) (by simp)
  have := congrArg (fun M => M ![h, k]) h2
  simpa [iteratedFDeriv_two_apply, Function.comp_def] using this

end Directional

/-- In one variable, `∂²f/∂z∂z̄` is the complex Hessian in the direction `1`. -/
theorem dz_dzbar_eq_complexHessian (f : ℂ → ℂ) (z : ℂ) :
    dz (dzbar f) z = complexHessian f z 1 1 := by
  have h1 : dzbar f = partialZbar f 1 := by
    funext y
    simp [dzbar, partialZbar]
  rw [complexHessian, ← h1]
  simp [dz, partialZ]

/-- **`Δ = 4 ∂²/∂z∂z̄`.** For `f : ℂ → ℂ` of class `C²` at `z`,
`Δ f(z) = ∂²f/∂x² + ∂²f/∂y² = 4 ∂²f/∂z∂z̄ (z)`, where `Δ` is Mathlib's Laplacian for the
Euclidean structure of `ℂ = ℝ²`. The `C²` hypothesis gives `∂_x∂_y f = ∂_y∂_x f`, which cancels the
mixed terms. -/
theorem laplacian_eq_four_mul_dz_dzbar {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z = 4 * dz (dzbar f) z := by
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  rw [dz_dzbar_eq_complexHessian, complexHessian_eq hf,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]
  linear_combination hs

/-- The real form of `Δ = 4 ∂²/∂z∂z̄`: for real `u` of class `C²` at `z`,
`Δ u(z) = 4 ∂²u/∂z∂z̄ (z)`. -/
theorem laplacian_real_eq_four_mul_dz_dzbar {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ((Laplacian.laplacian u z : ℝ) : ℂ) = 4 * dz (dzbar fun w => (u w : ℂ)) z := by
  have hf : ContDiffAt ℝ 2 (fun w => (u w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hu
  rw [← laplacian_eq_four_mul_dz_dzbar hf]
  exact (hu.laplacian_CLM_comp_left (l := Complex.ofRealCLM)).symm

/-- **The complex Hessian of a real function is Hermitian:** for real `u` of class `C²` at `x`,
`conj (H(u)(x)(v, w)) = H(u)(x)(w, v)`. The symmetry `D²u(a, b) = D²u(b, a)` of the real second
derivative is where `C²` is used. -/
theorem complexHessian_conj_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    (starRingEnd ℂ) (complexHessian (fun y => (u y : ℂ)) x v w) =
      complexHessian (fun y => (u y : ℂ)) x w v := by
  have hf : ContDiffAt ℝ 2 (fun w => (u w : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [complexHessian_eq hf, complexHessian_eq hf]
  simp only [complexHessian_ofReal_eq hu]
  rw [hs.eq w v, hs.eq (Complex.I • w) (Complex.I • v), hs.eq w (Complex.I • v),
    hs.eq (Complex.I • w) v]
  simp [map_mul, map_sub, map_add, map_ofNat]
  ring

/-- **The Levi form.** For real `u` of class `C²` at `x`, the quadratic form of the complex
Hessian is real and equals `H(u)(x)(v, v) = ¼ (D²u(v, v) + D²u(i v, i v))`. The mixed terms
`D²u(v, i v) − D²u(i v, v)` cancel by symmetry of the second derivative. -/
theorem complexHessian_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v : E) :
    complexHessian (fun y => (u y : ℂ)) x v v =
      (((fderiv ℝ (fderiv ℝ u) x v v +
        fderiv ℝ (fderiv ℝ u) x (Complex.I • v) (Complex.I • v)) / 4 : ℝ) : ℂ) := by
  have hf : ContDiffAt ℝ 2 (fun w => (u w : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [complexHessian_eq hf]
  simp only [complexHessian_ofReal_eq hu]
  rw [hs.eq v (Complex.I • v)]
  push_cast
  ring

/-- In coordinates on `ℂⁿ`, the matrix `(∂²u/∂z_j ∂z̄_k)_{j,k}` of a real `C²` function is a
Hermitian matrix. -/
theorem complexHessian_isHermitian {n : ℕ} {u : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}
    (hu : ContDiffAt ℝ 2 u x) :
    (Matrix.of fun j k : Fin n =>
      complexHessian (fun y => (u y : ℂ)) x (Pi.single j 1) (Pi.single k 1)).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  exact complexHessian_conj_symm hu _ _

end RicciFlow.Complex.Wirtinger
