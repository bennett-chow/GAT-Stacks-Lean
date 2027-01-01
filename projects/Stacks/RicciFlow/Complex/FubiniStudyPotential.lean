/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.Wirtinger
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The complex Hessian of the Fubini–Study potential

Source: Differential Geometry Stacks Project, *complex geometry*,
`kahler-geometry/kahler-potentials.html#projective-space` (the Fubini–Study potential in an
affine chart of `ℂℙⁿ`).

On `ℂⁿ` write `|z|² = ∑ᵢ |zᵢ|²` and `w = 1 + |z|²`. The Fubini–Study potential is the real
function `φ(z) = log(1 + |z|²)`. We compute its complex Hessian `∂²φ/∂zⱼ∂z̄ₖ` with the
Wirtinger operators of `RicciFlow.Complex.Wirtinger` (`complexHessian`, which is
`∂_v ∂̄_w` with the factor `½` in each of `∂` and `∂̄`):

* `complexHessian_log_one_add_normSq`: the matrix `(∂²φ/∂zⱼ∂z̄ₖ)ⱼₖ` equals
  `Hⱼₖ = (w δⱼₖ − z̄ⱼ zₖ) / w²`.

The computation has two steps.

1. `partialZbar_potential`: `∂φ/∂z̄ₖ = zₖ / w`. Indeed `D(|z|²)(h) = 2 ∑ᵢ Re(hᵢ z̄ᵢ)`, so
   `D(|z|²)(eₖ) = 2 Re zₖ` and `D(|z|²)(i eₖ) = 2 Im zₖ`, and
   `∂̄ₖ log w = ½ w⁻¹ (2 Re zₖ + i · 2 Im zₖ) = zₖ / w`.
2. `partialZ_aux`: `∂ⱼ (zₖ / w) = δⱼₖ / w − zₖ z̄ⱼ / w²`, by the product rule, since
   `∂ⱼ zₖ = δⱼₖ` and `∂ⱼ w⁻¹ = −w⁻² ∂ⱼ|z|² = −w⁻² z̄ⱼ`.

The right side is exactly the matrix of `RicciFlow.Complex.FubiniStudy` (the related development), which
proves that it is Hermitian positive definite with determinant `w^{-(n+1)}`; together the two
files say that `log(1 + |z|²)` is strictly plurisubharmonic on `ℂⁿ`. At `z = 0` the matrix is
the identity, the complex Hessian of `|z|²`. The corresponding real form is **twice** the book's
Euclidean form, whose potential is `|z|²/2`. By the displayed formula `H(z) − I = O(|z|²)`, so
the first derivatives at `0` also agree with those of this doubled constant form.
-/

namespace RicciFlow.Complex.FubiniStudyPotential

open RicciFlow.Complex.Wirtinger

/-- The real derivative of `|y|² = ∑ᵢ |yᵢ|²` on `ℂⁿ` is `h ↦ ∑ᵢ 2 ⟪yᵢ, hᵢ⟫_ℝ`, where
`⟪a, b⟫_ℝ = Re(b ā)` is the real inner product of `ℂ = ℝ²`. -/
theorem hasFDerivAt_sum_normSq {n : ℕ} (y : Fin n → ℂ) :
    HasFDerivAt (fun y : Fin n → ℂ => ∑ i, Complex.normSq (y i))
      (∑ i, (2 • (innerSL ℝ (y i))).comp (ContinuousLinearMap.proj (R := ℝ) i)) y := by
  simp only [Complex.normSq_eq_norm_sq]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hp : HasFDerivAt (fun y : Fin n → ℂ => y i) (ContinuousLinearMap.proj (R := ℝ) i) y :=
    hasFDerivAt_apply i y
  simpa [ContinuousLinearMap.comp_smul] using HasFDerivAt.norm_sq hp

/-- The derivative of `|y|²` in the coordinate direction `c eₖ` is `2 Re(c ȳₖ)`. For `c = 1`
this is `2 Re yₖ`; for `c = i` it is `2 Im yₖ`. -/
theorem sum_normSq_deriv_single {n : ℕ} (y : Fin n → ℂ) (k : Fin n) (c : ℂ) :
    (∑ i, (2 • (innerSL ℝ (y i))).comp (ContinuousLinearMap.proj (R := ℝ) i))
      (Pi.single k c) = 2 * (c * (starRingEnd ℂ) (y k)).re := by
  rw [sum_apply, Finset.sum_eq_single k]
  · simp [Complex.inner]
    ring
  · intro i _ hi
    simp [hi]
  · simp

/-- The weight `w = 1 + |y|²` is positive, so `log w` and `w⁻¹` are smooth everywhere. -/
theorem one_add_sum_normSq_pos {n : ℕ} (y : Fin n → ℂ) :
    0 < 1 + ∑ i, Complex.normSq (y i) :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- The real derivative of the Fubini–Study potential `log(1 + |y|²)`, viewed as a complex
valued function: `w⁻¹ D(|y|²)` cast to `ℂ`. Positivity of `w` is used for the logarithm. -/
theorem hasFDerivAt_potential {n : ℕ} (y : Fin n → ℂ) :
    HasFDerivAt (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i, Complex.normSq (y i)) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((1 + ∑ i, Complex.normSq (y i))⁻¹ •
        ∑ i, (2 • (innerSL ℝ (y i))).comp (ContinuousLinearMap.proj (R := ℝ) i))) y :=
  Complex.ofRealCLM.hasFDerivAt.comp y
    (HasFDerivAt.log ((hasFDerivAt_sum_normSq y).const_add 1) (one_add_sum_normSq_pos y).ne')

/-- `c eₖ = Pi.single k c`: the coordinate vector `eₖ` scaled by `c`. -/
theorem smul_single_one {n : ℕ} (k : Fin n) (c : ℂ) :
    (c • Pi.single k (1 : ℂ) : Fin n → ℂ) = Pi.single k c := by
  ext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- **First derivative.** `∂/∂z̄ₖ log(1 + |y|²) = yₖ / (1 + |y|²)` at every point `y`, as
an equality of functions. This is `½ w⁻¹ (2 Re yₖ + i · 2 Im yₖ)`. -/
theorem partialZbar_potential {n : ℕ} (k : Fin n) :
    partialZbar (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i, Complex.normSq (y i)) : ℝ) : ℂ))
      (Pi.single k 1) = fun y => y k * (((1 + ∑ i, Complex.normSq (y i))⁻¹ : ℝ) : ℂ) := by
  funext y
  rw [partialZbar, (hasFDerivAt_potential y).fderiv, smul_single_one]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    sum_normSq_deriv_single, smul_eq_mul, Complex.ofRealCLM_apply]
  apply Complex.ext <;> simp <;> ring

/-- The real derivative of `w⁻¹ = (1 + |y|²)⁻¹`, cast to `ℂ`: `−w⁻² D(|y|²)`. -/
theorem hasFDerivAt_inv_one_add {n : ℕ} (y : Fin n → ℂ) :
    HasFDerivAt (fun y : Fin n → ℂ => (((1 + ∑ i, Complex.normSq (y i))⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((-((1 + ∑ i, Complex.normSq (y i)) ^ 2)⁻¹) •
        ∑ i, (2 • (innerSL ℝ (y i))).comp (ContinuousLinearMap.proj (R := ℝ) i))) y :=
  Complex.ofRealCLM.hasFDerivAt.comp y
    ((hasDerivAt_inv (one_add_sum_normSq_pos y).ne').comp_hasFDerivAt y
      ((hasFDerivAt_sum_normSq y).const_add 1))

/-- **Second derivative.** `∂/∂zⱼ (zₖ / w) = (w δⱼₖ − z̄ⱼ zₖ) / w²` with `w = 1 + |z|²`.
The product rule gives `δⱼₖ / w − zₖ (Re zⱼ − i Im zⱼ) / w²`; `w ≠ 0` clears the
denominators. -/
theorem partialZ_aux {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) :
    partialZ (fun y : Fin n → ℂ => y k * (((1 + ∑ i, Complex.normSq (y i))⁻¹ : ℝ) : ℂ))
      (Pi.single j 1) z =
    (((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) * (if j = k then 1 else 0) - star (z j) * z k) /
      ((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) ^ 2 := by
  have hc : HasFDerivAt (fun y : Fin n → ℂ => y k) (ContinuousLinearMap.proj (R := ℝ) k) z :=
    hasFDerivAt_apply k z
  have hg : HasFDerivAt
      (fun y : Fin n → ℂ => y k * (((1 + ∑ i, Complex.normSq (y i))⁻¹ : ℝ) : ℂ)) _ z :=
    HasFDerivAt.mul hc (hasFDerivAt_inv_one_add z)
  rw [partialZ, hg.fderiv, smul_single_one]
  have hw0 : (1 + ∑ i, Complex.normSq (z i)) ≠ 0 := (one_add_sum_normSq_pos z).ne'
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_normSq_deriv_single,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  generalize (1 + ∑ i, Complex.normSq (z i)) = w at hw0 ⊢
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw0
  rw [eq_div_iff (pow_ne_zero 2 hwC)]
  by_cases hjk : j = k
  · subst hjk
    apply Complex.ext <;> simp [sq] <;> field_simp <;> ring
  · rw [Pi.single_eq_of_ne (Ne.symm hjk), Pi.single_eq_of_ne (Ne.symm hjk)]
    simp only [hjk, ↓reduceIte]
    apply Complex.ext <;> simp [sq] <;> field_simp <;> ring

/-- **The complex Hessian of the Fubini–Study potential.** For `z ∈ ℂⁿ`, with
`w = 1 + |z|²`, `∂²/∂zⱼ∂z̄ₖ log(1 + |z|²) = (w δⱼₖ − z̄ⱼ zₖ) / w²`. The left side is the
Wirtinger complex Hessian `complexHessian φ z eⱼ eₖ = ∂ⱼ ∂̄ₖ φ (z)`; the right side is the
Fubini–Study matrix of `RicciFlow.Complex.FubiniStudy` (the related development). No hypothesis is needed,
since `w ≥ 1`. -/
theorem complexHessian_log_one_add_normSq {n : ℕ} (z : Fin n → ℂ) :
    (Matrix.of fun j k : Fin n =>
      complexHessian
        (fun y : Fin n → ℂ => ((Real.log (1 + ∑ i, Complex.normSq (y i)) : ℝ) : ℂ)) z
        (Pi.single j 1) (Pi.single k 1)) =
    Matrix.of fun j k : Fin n =>
      (((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) * (if j = k then 1 else 0) - star (z j) * z k) /
        ((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) ^ 2 := by
  ext j k
  rw [Matrix.of_apply, Matrix.of_apply, complexHessian, partialZbar_potential, partialZ_aux]

end RicciFlow.Complex.FubiniStudyPotential
