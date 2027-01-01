/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Pointwise first variation of the area element

Let `D` be the `n × m` Jacobian matrix of a parametrized patch `F : Ω ⊆ ℝᵐ → ℝⁿ` at one point,
and let `E` be the Jacobian of a variation field `V` at the same point. The varied patch
`F + tV` has Jacobian `D + tE` and Gram matrix `G(t) = (D + tE)ᵀ (D + tE)`, whose entries are
`G_ij(t) = ⟨∂_i F_t, ∂_j F_t⟩`. Its area element is `√det G(t)`.

The main result `hasDerivAt_sqrt_det_gram_add_smul` is the pointwise first variation formula:
if `F` is an immersion at the point, so `det G(0) ≠ 0`, then
`d/dt|₀ √det G(t) = √det G(0) · tr (G(0)⁻¹ Dᵀ E)`.
The trace `tr (G⁻¹ Dᵀ E) = ∑ G^{ij} ⟨∂_i F, ∂_j V⟩` is the tangential divergence `div_Σ V`.
This is the integrand of the first variation formula in the Differential Geometry Stacks
Project (ricciflow.org, minimal submanifolds, sections "mean curvature", "trace", "variation").

The proof uses Jacobi's formula in the polynomial form of Mathlib
(`Matrix.det_one_add_X_smul`): `det (1 + X K) = 1 + (tr K) X + O(X²)`, applied over the
polynomial ring to absorb the `t²` term of `G(t)`.
-/

open Matrix Polynomial

namespace RicciFlow.MeasureTheory.FirstVariation

/-- Jacobi's formula to first order with a quadratic perturbation: for square real matrices
`M` and `L`, the polynomial `det (1 + X (M + X L))` equals `1 + (tr M) X` plus a multiple of
`X²`. The quadratic term `X² L` does not affect the coefficient of `X`. -/
theorem exists_det_one_add_X_smul_add (m : ℕ) (M L : Matrix (Fin m) (Fin m) ℝ) :
    ∃ W : ℝ[X], det (1 + (X : ℝ[X]) • (M.map C + (X : ℝ[X]) • L.map C)) =
      1 + C (trace M) * X + X ^ 2 * W := by
  set K : Matrix (Fin m) (Fin m) ℝ[X] := M.map C + (X : ℝ[X]) • L.map C with hK
  have h := det_one_add_X_smul K
  let φ : ℝ[X][X] →+* ℝ[X] := Polynomial.eval₂RingHom (RingHom.id _) X
  have h2 := congrArg φ h
  rw [RingHom.map_det] at h2
  have hmap : φ.mapMatrix (1 + (X : ℝ[X][X]) • K.map C) = 1 + (X : ℝ[X]) • K := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [RingHom.mapMatrix_apply, coe_eval₂RingHom, map_apply, Matrix.add_apply,
        one_apply_eq, Matrix.smul_apply, smul_eq_mul, X_mul_C, eval₂_add, eval₂_one, eval₂_mul,
        eval₂_C, RingHom.id_apply, eval₂_X, coeff_add, add_right_inj, φ]
      rw [X_mul]
    · simp only [RingHom.mapMatrix_apply, coe_eval₂RingHom, map_apply, Matrix.add_apply,
        one_apply_ne hij, Matrix.smul_apply, smul_eq_mul, X_mul_C, zero_add, eval₂_mul, eval₂_C,
        RingHom.id_apply, eval₂_X, φ]
      rw [X_mul]
  rw [hmap] at h2
  have htr : trace K = C (trace M) + X * C (trace L) := by
    rw [hK, trace_add, trace_smul, smul_eq_mul, ← AddMonoidHom.map_trace C M,
      ← AddMonoidHom.map_trace C L]
  refine ⟨C (trace L) + φ (det (1 + (X : ℝ[X][X]) • K.map C)).divX.divX, ?_⟩
  rw [h2]
  simp only [map_add, map_one, map_mul, map_pow, φ, Polynomial.coe_eval₂RingHom, eval₂_X,
    smul_eq_C_mul, eval₂_C, RingHom.id_apply, htr]
  ring

/-- Pointwise first variation of the area element `√det ((D + tE)ᵀ (D + tE))` of a varied
patch, at `t = 0`. Here `D` is the Jacobian of an immersion (the hypothesis
`det (Dᵀ D) ≠ 0` says exactly that the columns of `D` are independent) and `E` is the Jacobian
of the variation field. The derivative is `√det G · tr (G⁻¹ Dᵀ E)` with `G = Dᵀ D`, that is,
area element times tangential divergence. The hypothesis `det G ≠ 0` is used twice: to invert
`G` and to differentiate the square root at a nonzero value. -/
theorem hasDerivAt_sqrt_det_gram_add_smul {m n : ℕ} (D E : Matrix (Fin n) (Fin m) ℝ)
    (hD : (D.transpose * D).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt ((D + t • E).transpose * (D + t • E)).det)
      (Real.sqrt (D.transpose * D).det * ((D.transpose * D)⁻¹ * (D.transpose * E)).trace) 0 := by
  set G := D.transpose * D with hG
  set B := D.transpose * E + E.transpose * D with hB
  set M := G⁻¹ * B with hM
  set L := G⁻¹ * (E.transpose * E) with hL
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hD
  have hfac : ∀ t : ℝ, (D + t • E).transpose * (D + t • E) = G * (1 + t • (M + t • L)) := by
    intro t
    have h1 : G * (1 + t • (M + t • L)) = G + t • B + (t * t) • (E.transpose * E) := by
      simp only [hM, hL, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        mul_nonsing_inv G hu, Matrix.one_mul, smul_add, smul_smul]
      abel
    rw [h1, hG, hB]
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    abel
  obtain ⟨W, hW⟩ := exists_det_one_add_X_smul_add m M L
  have heval : ∀ t : ℝ, ((D + t • E).transpose * (D + t • E)).det =
      G.det * (1 + C (trace M) * X + X ^ 2 * W).eval t := by
    intro t
    rw [hfac, det_mul, ← hW, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [one_apply_ne hij]; ring
  have hdet : HasDerivAt (fun t : ℝ => ((D + t • E).transpose * (D + t • E)).det)
      (G.det * trace M) 0 := by
    simp_rw [heval]
    convert ((1 + C (trace M) * X + X ^ 2 * W).hasDerivAt 0).const_mul G.det using 2
    simp [derivative_mul, derivative_pow]
  have h0 : ((D + (0 : ℝ) • E).transpose * (D + (0 : ℝ) • E)).det = G.det := by simp [hG]
  have hsq := hdet.sqrt (by rw [h0]; exact hD)
  rw [h0] at hsq
  convert hsq using 1
  have htr : trace M = 2 * (G⁻¹ * (D.transpose * E)).trace := by
    rw [hM, hB, Matrix.mul_add, trace_add, two_mul]
    congr 1
    rw [← trace_transpose, transpose_mul, transpose_nonsing_inv, transpose_mul, transpose_transpose,
      trace_mul_comm, hG, transpose_mul, transpose_transpose]
  rw [htr]
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · simp [Real.sqrt_eq_zero'.mpr hneg.le]
  · have hs : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    rw [Real.sq_sqrt hpos.le]
    try ring

end RicciFlow.MeasureTheory.FirstVariation
