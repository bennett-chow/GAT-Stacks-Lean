/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The derivative of a volume element at an orthonormal frame

Let `G(t)` be the Gram matrix of the coordinate tangent vectors of a moving immersion,
so `G_ij(t) = ⟨∂_i F_t, ∂_j F_t⟩` and the volume density is `√(det G(t))`. Suppose the
coordinate tangents are orthonormal at `t₀`, so `G(t₀) = I`. Then

  `∂_t det G = tr ∂_t G = ∑_i ∂_t G_ii` and `∂_t √(det G) = ½ ∑_i ∂_t G_ii` at `t₀`.

This is the step "differentiate a small volume element" in the first variation formula.

**Why.** Expand `det G = ∑_σ sign σ ∏_i G_{σ i, i}`. The product rule differentiates one
factor `G_{σ j, j}` at a time and leaves `∏_{i ≠ j} G_{σ i, i}(t₀) = ∏_{i ≠ j} δ_{σ i, i}`.
This is zero unless `σ` fixes every `i ≠ j`; then `σ` also fixes `j`, so `σ = id`.
Only the identity permutation survives, and it contributes `∑_j ∂_t G_jj`.
For the square root, `det G(t₀) = 1`, so the chain rule divides by `2 √1 = 2`.

The matrix is only assumed differentiable entry by entry at the single time `t₀`;
no symmetry of `G` is used.

**A general basis.** If the coordinate tangents are only a basis at `t₀`, so `G(t₀)` is
invertible but not `I`, put `A = G(t₀)⁻¹` and `H(t) = A G(t)`. Then `H(t₀) = I`,
`H′(t₀) = A G′(t₀)` and `G(t) = G(t₀) H(t)`, so `det G(t) = det G(t₀) · det H(t)`.
The orthonormal case applied to `H` gives Jacobi's formula
`∂_t det G = det G(t₀) · tr(G(t₀)⁻¹ G′)`, and, when `det G(t₀) > 0`,
`∂_t √(det G) = √(det G(t₀)) · ½ tr(G(t₀)⁻¹ G′)` at `t₀`.
-/

namespace RicciFlow.Geometry.Submanifold

open Matrix Equiv

/-- At a time where a differentiable matrix path equals the identity, the derivative of
its determinant is the trace of its derivative. -/
theorem hasDerivAt_det_of_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {G' : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t₀) (h1 : G t₀ = 1) :
    HasDerivAt (fun t => (G t).det) G'.trace t₀ := by
  have hfun : (fun t => (G t).det) =
      fun t => ∑ σ : Perm n, (Perm.sign σ : ℝ) * ∏ i, G t (σ i) i := by
    funext t; exact det_apply' (G t)
  rw [hfun]
  have hterm : ∀ σ : Perm n, HasDerivAt (fun t => (Perm.sign σ : ℝ) * ∏ i, G t (σ i) i)
      ((Perm.sign σ : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, G t₀ (σ j) j) * G' (σ i) i) t₀ := by
    intro σ
    have := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => G t (σ i) i) (f' := fun i => G' (σ i) i)
      (fun i _ => hG (σ i) i)
    simpa [smul_eq_mul] using this.const_mul (Perm.sign σ : ℝ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  convert hsum using 1
  -- Only the identity permutation contributes.
  rw [Finset.sum_eq_single (1 : Perm n)]
  · simp [h1, Matrix.trace, one_apply]
  · intro σ _ hσ
    have hne : ∃ k, σ k ≠ k := by
      by_contra h; push Not at h; exact hσ (Perm.ext h)
    obtain ⟨k, hk⟩ := hne
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    -- Some `j ≠ i` is moved by `σ`, so the remaining product vanishes.
    have : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_cases hki : k = i
      · subst hki
        refine ⟨σ k, fun h => hk h, fun h => hk (σ.injective h)⟩
      · exact ⟨k, hki, hk⟩
    obtain ⟨j, hji, hj⟩ := this
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩)]
    · simp
    · simp [h1, one_apply, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Derivative of the volume density at an orthonormal frame.** If the Gram matrix `G`
of the coordinate tangents is differentiable entrywise at `t₀` and `G(t₀) = I`, then
`∂_t √(det G) = ½ ∑_i ∂_t G_ii` at `t₀`. -/
theorem hasDerivAt_sqrt_det_of_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {G' : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t₀) (h1 : G t₀ = 1) :
    HasDerivAt (fun t => Real.sqrt (G t).det) ((1 / 2) * ∑ i, G' i i) t₀ := by
  have hd := (hasDerivAt_det_of_eq_one hG h1).sqrt (by simp [h1])
  convert hd using 1
  simp [h1, Matrix.trace]
  ring

/-- **Jacobi's formula at an invertible matrix.** If a matrix path `G` is differentiable
entrywise at `t₀` and `G(t₀)` is invertible, then
`∂_t det G = det G(t₀) · tr(G(t₀)⁻¹ G′)` at `t₀`. -/
theorem hasDerivAt_det {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {G' : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t₀) (hu : IsUnit (G t₀).det) :
    HasDerivAt (fun t => (G t).det) ((G t₀).det * ((G t₀)⁻¹ * G').trace) t₀ := by
  set A := (G t₀)⁻¹ with hA
  -- Left multiplication by the fixed inverse gives `H(t₀) = I` for `H(t) = A G(t)`. The
  -- identity-case lemma works for arbitrary matrix paths, so `H(t)` need not be symmetric.
  have hH : ∀ i j, HasDerivAt (fun t => (A * G t) i j) ((A * G') i j) t₀ := by
    intro i j
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hG k j).const_mul (A i k)
  have h1 : A * G t₀ = 1 := Matrix.nonsing_inv_mul _ hu
  have hdet := (hasDerivAt_det_of_eq_one hH h1).const_mul (G t₀).det
  have hfun : (fun t => (G t).det) = fun t => (G t₀).det * (A * G t).det := by
    funext t
    rw [← Matrix.det_mul, hA, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  rw [hfun]
  exact hdet

/-- **Derivative of the volume density in a general basis.** If the Gram matrix `G` is
differentiable entrywise at `t₀` and `det G(t₀) > 0`, then
`∂_t √(det G) = √(det G(t₀)) · ½ tr(G(t₀)⁻¹ G′)` at `t₀`. -/
theorem hasDerivAt_sqrt_det {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℝ → Matrix n n ℝ} {G' : Matrix n n ℝ} {t₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t₀) (hpos : 0 < (G t₀).det) :
    HasDerivAt (fun t => Real.sqrt (G t).det)
      (Real.sqrt (G t₀).det * ((1 / 2) * ((G t₀)⁻¹ * G').trace)) t₀ := by
  have hd := (hasDerivAt_det hG (isUnit_iff_ne_zero.2 hpos.ne')).sqrt hpos.ne'
  convert hd using 1
  have hs : Real.sqrt (G t₀).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  rw [Real.sq_sqrt hpos.le, mul_comm]

end RicciFlow.Geometry.Submanifold
