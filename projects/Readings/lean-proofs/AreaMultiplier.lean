/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # First variation of the area multiplier of a plane

Source: DG Stacks, geometric measure theory, page `plane-jacobian`, section `#gram`
(generalizing `minimal-submanifolds#trace`).

Let `E` be a finite-dimensional real inner product space, `S` an `m`-dimensional linear
subspace with orthonormal basis `e₁, …, eₘ`, and `B : E → E` a linear map. For a real
parameter `s` the map `x ↦ x + s B x` carries `S` into `E`, and it multiplies `m`-dimensional
area on `S` by the *area multiplier*

  `J(s) = √(det G(s))`,  `G(s)ᵢⱼ = ⟪eᵢ + s B eᵢ, eⱼ + s B eⱼ⟫`.

In Lean `J(s)` is `LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype)`, the factor Mathlib's linear
area formula `LinearMap.hausdorffMeasure_image` uses; `LinearMap.normDet_sq_eq_det_gram` identifies
its square with `det G(s)`.

**Theorem.** `J(0) = 1` and `J'(0) = div_S B = ∑ᵢ ⟪eᵢ, B eᵢ⟫`.

*Proof.* Expanding the inner products,
`G(s) = I + s M + s² N` with `Mᵢⱼ = ⟪eᵢ, B eⱼ⟫ + ⟪B eᵢ, eⱼ⟫` and `Nᵢⱼ = ⟪B eᵢ, B eⱼ⟫`
(orthonormality gives the `I`). So `det G(s) = p(s)` for the polynomial
`p = det (1 + X M + X² N)`. Modulo `X²` this is `det (1 + X M)`, whose coefficient of `X`
is `tr M` (`Matrix.coeff_det_one_add_X_smul_one`); hence `p(0) = 1` and
`p'(0) = tr M = 2 ∑ᵢ ⟪eᵢ, B eᵢ⟫`. Since `J ≥ 0`, `J = √p`, and the chain rule at `p(0) = 1`
gives `J'(0) = p'(0) / 2`. ∎

The uniform quadratic remainder of the queue entry (constants depending only on `m` and `‖B‖`)
is not proved here.
-/

namespace RicciFlow.MeasureTheory.AreaMultiplier

open Polynomial

/-- The coefficient of `X` in `det (1 + X M + X² N)` is the trace of `M`.

Here `M` and `N` are real square matrices, embedded as constant polynomial matrices. The `X² N`
term cannot contribute to the coefficient of `X`, since the determinant is unchanged modulo
`X²` when it is dropped; the remaining coefficient is Mathlib's
`Matrix.coeff_det_one_add_X_smul_one`. -/
theorem coeff_one_det_one_add_X_smul_add_X_sq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) :
    (Matrix.det (1 + (X : ℝ[X]) • M.map C + (X : ℝ[X]) ^ 2 • N.map C)).coeff 1 = M.trace := by
  have hdvd : (X : ℝ[X]) ^ 2 ∣ Matrix.det (1 + (X : ℝ[X]) • M.map C + (X : ℝ[X]) ^ 2 • N.map C)
      - Matrix.det (1 + (X : ℝ[X]) • M.map C) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      map_add]
    rw [add_eq_left, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨q, hq⟩ := hdvd
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) hq
  simp only [coeff_sub, coeff_X_pow_mul'] at h1
  have h2 := Matrix.coeff_det_one_add_X_smul_one M
  norm_num at h1
  linarith

/-- **Area multiplier at time zero.** For a subspace `S` of `E` and a linear map `B : E → E`,
the area multiplier `J(0) = normDet ((1 + 0 • B) ∘ S.subtype)` equals `1`: at `s = 0` the map
is the inclusion of `S`, an isometry. No hypothesis on `B` is used. -/
theorem normDet_zero_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (B : E →ₗ[ℝ] E) :
    LinearMap.normDet ((1 + (0 : ℝ) • B) ∘ₗ S.subtype) = 1 := by
  rw [zero_smul, add_zero, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.normDet_subtype]

/-- **First variation of the area multiplier.** Let `S` be a subspace of the finite-dimensional
real inner product space `E`, `e` an orthonormal basis of `S`, and `B : E → E` linear. The area
multiplier `J(s) = normDet ((1 + s • B) ∘ S.subtype) = √det ⟪eᵢ + s B eᵢ, eⱼ + s B eⱼ⟫` has
derivative at `s = 0` equal to the tangential divergence `div_S B = ∑ᵢ ⟪eᵢ, B eᵢ⟫`.

The sign convention: positive divergence means `S`-area grows to first order. The orthonormality
of `e` is used to make the Gram matrix at `s = 0` the identity; finite dimensionality of `E` gives
the finite-dimensional domain that `normDet` needs. The value is independent of the chosen
orthonormal basis, as the left side does not mention `e`. -/
theorem hasDerivAt_normDet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (B : E →ₗ[ℝ] E) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ S) :
    HasDerivAt (fun s : ℝ => LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype))
      (∑ i, inner ℝ (e i : E) (B (e i))) 0 := by
  classical
  set M : Matrix ι ι ℝ := Matrix.of fun i j =>
    inner ℝ (e i : E) (B (e j)) + inner ℝ (B (e i)) (e j : E) with hM
  set N : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (B (e i)) (B (e j)) with hN
  set p : ℝ[X] := Matrix.det (1 + (X : ℝ[X]) • M.map C + (X : ℝ[X]) ^ 2 • N.map C) with hp
  -- `J(s)² = det G(s) = p(s)`, with `G(s) = I + s M + s² N`.
  have heval : ∀ s : ℝ, (LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype)) ^ 2 = p.eval s := by
    intro s
    have h := LinearMap.normDet_sq_eq_det_gram (𝕜 := ℝ) ((1 + s • B) ∘ₗ S.subtype) e
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h, hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    have he := e.inner_eq_ite i j
    simp only [Submodule.coe_inner] at he
    simp [Matrix.gram_apply, hM, hN, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, he, Matrix.one_apply]
    split_ifs <;> simp only [eval_one, eval_zero] <;> ring
  -- Since `J ≥ 0`, `J = √p`.
  have hfun : (fun s : ℝ => LinearMap.normDet ((1 + s • B) ∘ₗ S.subtype)) =
      fun s => √(p.eval s) := by
    funext s
    rw [← heval, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  have h0 : p.eval 0 = 1 := by
    rw [← heval, normDet_zero_time, one_pow]
  have htr : M.trace = 2 * ∑ i, inner ℝ (e i : E) (B (e i)) := by
    simp only [Matrix.trace, hM, real_inner_comm, Matrix.diag_apply, Matrix.of_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (two_mul _).symm
  rw [hfun]
  -- Chain rule: `(√p)'(0) = p'(0) / (2 √p(0)) = tr M / 2`.
  have hd := (p.hasDerivAt 0).sqrt (by rw [h0]; norm_num)
  convert hd using 1
  rw [h0, ← coeff_zero_eq_eval_zero, coeff_derivative, hp,
    coeff_one_det_one_add_X_smul_add_X_sq_smul, htr]
  simp

end RicciFlow.MeasureTheory.AreaMultiplier
