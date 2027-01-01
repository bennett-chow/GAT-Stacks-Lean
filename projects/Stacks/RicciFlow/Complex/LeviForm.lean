/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.Wirtinger

/-! # The Levi form: `i ∂∂̄ u` is a semipositive `(1,1)`-form iff the complex Hessian is `≥ 0`

Let `E` be a complex normed space, `u : E → ℝ` of class `C²` at `x`, and let
`H(v, w) = ∂_v ∂̄_w u (x)` be the complex Hessian of `RicciFlow.Complex.Wirtinger`
(complex linear in `v`, conjugate linear in `w`; on `ℂⁿ` it is the matrix `u_{j k̄}`).
The real `2`-form `i ∂∂̄ u = i Σ u_{j k̄} dz_j ∧ dz̄_k` evaluated on real tangent vectors is
`i (H(X, Y) − H(Y, X)) = i (H(X, Y) − conj H(X, Y)) = −2 Im H(X, Y)`,
since `H` is Hermitian. We take this as the definition (`leviForm`):
`(i ∂∂̄ u)(X, Y) = −2 Im H(X, Y)`. The identification of this function with the differential
form `i ∂∂̄ u`, and its real bilinearity, are argued on paper; Lean works with the defined
function.

A real `(1,1)`-form `ω` is *semipositive* when `ω(X, J X) ≥ 0` for every `X`, where `J X = i X`.
This is the non-strict test: even a constant potential passes it. A Kähler form needs strict
positivity, `ω(X, J X) > 0` for every `X ≠ 0`, which is not treated here.
We prove:

* `leviForm_apply_I_smul`: `(i ∂∂̄ u)(X, i X) = 2 H(X, X)`, a real number;
* `leviForm_nonneg_iff` (headline): `i ∂∂̄ u` is semipositive at `x` if and only if the complex
  Hessian is positive semidefinite, `Re H(v, v) ≥ 0` for every `v` (and `H(v, v)` is real);
* `leviForm_nonneg_iff_real`: the same condition in real terms,
  `D²u(v, v) + D²u(i v, i v) ≥ 0` for every `v`; this is plurisubharmonicity at `x`;
* `leviForm_self` and `leviForm_I_smul_I_smul`: the defined function vanishes on the diagonal
  and is invariant under simultaneous multiplication by `i`; with real bilinearity (on paper)
  this makes `i ∂∂̄ u` a real form of type `(1,1)`.

Normalization: `(i ∂∂̄ |z|²)(X, i X) = 2 |X|²`, so `i ∂∂̄ |z|² = 2 dx ∧ dy` on `ℂ` is twice the
Euclidean form; the Euclidean potential is `|z|² / 2`.

Source: Differential Geometry Stacks Project, *complex geometry*,
`kahler-geometry/kahler-potentials` (the complex Hessian and positivity of `i ∂∂̄ φ`) and
`hermitian-metrics` (positive `(1,1)`-forms, `ω(X, J X) > 0`; the strict notion).
-/

namespace RicciFlow.Complex.LeviForm

open RicciFlow.Complex.Wirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real `2`-form `i ∂∂̄ u` at `x`, evaluated on real tangent vectors `X, Y`:
`(i ∂∂̄ u)(X, Y) = −2 Im H(u)(x)(X, Y)`, where `H` is the complex Hessian `∂_X ∂̄_Y u`.
On `ℂⁿ` this is `i Σ u_{j k̄} (X_j Ȳ_k − Y_j X̄_k)`. With this sign, `u = |z|²` gives
`(i ∂∂̄ |z|²)(X, i X) = 2 |X|²`, twice the Euclidean Kähler form; the Euclidean potential is
`|z|² / 2`. -/
noncomputable def leviForm (u : E → ℝ) (x X Y : E) : ℝ :=
  -2 * (complexHessian (fun y => (u y : ℂ)) x X Y).im

/-- The complex Hessian is conjugate linear in its second slot; for the scalar `i`:
`H(v, i w) = −i H(v, w)`. Proved from the real formula of `complexHessian_eq`, which needs `C²`. -/
theorem complexHessian_I_smul_right {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    complexHessian f x v (Complex.I • w) = -Complex.I * complexHessian f x v w := by
  rw [complexHessian_eq hf, complexHessian_eq hf, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [map_neg]
  linear_combination (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ f) x v (Complex.I • w)
    - fderiv ℝ (fderiv ℝ f) x (Complex.I • v) w) * Complex.I_sq

/-- The complex Hessian is complex linear in its first slot; for the scalar `i`:
`H(i v, w) = i H(v, w)`. -/
theorem complexHessian_I_smul_left {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    complexHessian f x (Complex.I • v) w = Complex.I * complexHessian f x v w := by
  rw [complexHessian_eq hf, complexHessian_eq hf, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [map_neg, neg_apply]
  linear_combination (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ f) x (Complex.I • v) w
    - fderiv ℝ (fderiv ℝ f) x v (Complex.I • w)) * Complex.I_sq

/-- **The value of `i ∂∂̄ u` on `(X, J X)`.** For real `u` of class `C²` at `x`,
`(i ∂∂̄ u)(X, i X) = 2 Re H(X, X)`. Indeed `H(X, i X) = −i H(X, X)` by conjugate linearity,
and `−2 Im (−i z) = 2 Re z`. -/
theorem leviForm_apply_I_smul {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (X : E) :
    leviForm u x X (Complex.I • X) =
      2 * (complexHessian (fun y => (u y : ℂ)) x X X).re := by
  have hf : ContDiffAt ℝ 2 (fun y => (u y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  rw [leviForm, complexHessian_I_smul_right hf]
  simp [Complex.mul_im]

/-- **Semipositivity of `i ∂∂̄ u` is semipositivity of the complex Hessian.** For real `u` of class
`C²` at `x`, the `(1,1)`-form `i ∂∂̄ u` is semipositive at `x`, `(i ∂∂̄ u)(X, i X) ≥ 0` for all
`X`, if and only if the complex Hessian is positive semidefinite, `Re H(v, v) ≥ 0` for all
`v`. The `C²` hypothesis is used through `complexHessian_eq`, the real formula for `H`; it
also makes `H(v, v)` real (`RicciFlow.Complex.Wirtinger.complexHessian_self`). -/
theorem leviForm_nonneg_iff {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (∀ X : E, 0 ≤ leviForm u x X (Complex.I • X)) ↔
      ∀ v : E, 0 ≤ (complexHessian (fun y => (u y : ℂ)) x v v).re := by
  simp only [leviForm_apply_I_smul hu]
  constructor
  · intro h v
    linarith [h v]
  · intro h X
    linarith [h X]

/-- **Plurisubharmonicity at a point, in real terms.** For real `u` of class `C²` at `x`,
`i ∂∂̄ u` is semipositive at `x` if and only if `D²u(v, v) + D²u(i v, i v) ≥ 0` for every `v`,
that is, the restriction of `u` to every complex line through `x` has nonnegative Laplacian
there. This uses `complexHessian_self`: `H(v, v) = ¼ (D²u(v, v) + D²u(i v, i v))`. -/
theorem leviForm_nonneg_iff_real {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (∀ X : E, 0 ≤ leviForm u x X (Complex.I • X)) ↔
      ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ u) x v v +
        fderiv ℝ (fderiv ℝ u) x (Complex.I • v) (Complex.I • v) := by
  rw [leviForm_nonneg_iff hu]
  simp only [complexHessian_self hu, Complex.ofReal_re]
  refine forall_congr' fun v => ?_
  constructor <;> intro h <;> linarith

/-- `i ∂∂̄ u` is alternating on the diagonal: `(i ∂∂̄ u)(X, X) = 0`, because `H(X, X)` is real
for real `u` of class `C²` (`complexHessian_self`). -/
theorem leviForm_self {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (X : E) :
    leviForm u x X X = 0 := by
  rw [leviForm, complexHessian_self hu, Complex.ofReal_im, mul_zero]

/-- `i ∂∂̄ u` is `J`-invariant, `(i ∂∂̄ u)(i X, i Y) = (i ∂∂̄ u)(X, Y)`: it has type `(1,1)`.
This is `H(i X, i Y) = i · (−i) H(X, Y) = H(X, Y)`. -/
theorem leviForm_I_smul_I_smul {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (X Y : E) :
    leviForm u x (Complex.I • X) (Complex.I • Y) = leviForm u x X Y := by
  have hf : ContDiffAt ℝ 2 (fun y => (u y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  rw [leviForm, leviForm, complexHessian_I_smul_left hf, complexHessian_I_smul_right hf,
    ← mul_assoc, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
    one_mul]

end RicciFlow.Complex.LeviForm
