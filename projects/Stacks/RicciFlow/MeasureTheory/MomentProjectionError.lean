/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The linear algebra in the moment equation

Source: Geometric Measure Theory, Chapter 12, §9, "An equation for the projected height"
(`/threetheorems/geometric-measure-theory/moment-equation.html`, sections `#vertical`,
`#horizontal`, `#line`, `#project` and `#small`).

The moment equation `Δ v = F - ∑ ∂_a G_a + ∑ ∂_ab K_ab` is obtained by testing the first
variation of a varifold with a vertical field `φ(y) e_ℓ` and a horizontal field `z_ℓ ∇φ(y)`.
This file checks the finite-dimensional steps of that argument. It does not formalize
varifolds, the first variation, the measures `F, G, K` or their limits.

* `coord_trace`: tracing a matrix `A = DX` on vectors `u_r` gives `∑ P_ik A_ik` with
  `P_ik = ∑_r (u_r)_i (u_r)_k`. When the `u_r` are an orthonormal basis of the plane `S`, `P` is
  the orthogonal projection onto `S`, and this is the coordinate formula
  `div_S X = ∑ P_ik ∂_k X_i` (that `P` is the projection is not proved here).
* `line_picture`: the two-coordinate picture. Along the unit tangent `u = (cos t, sin t)` the
  fields `(0, φ(y))` and `(z φ'(y), 0)` have derivatives `(0, c φ')` and `(s φ' + z c φ'', 0)`;
  their divergences `c s φ'` and `c s φ' + z c² φ''` differ by `z c² φ''`, which is even in `t`.
* `mixed_cancel`: symmetry `P_aℓ = P_ℓa` cancels the mixed terms when the vertical identity is
  subtracted from the horizontal one, leaving `z ∑_ab P_ab ∂_ab φ`.
* `diag_error_le`, `rotated_entry_le`, `projection_error_le`: in principal-angle coordinates the
  horizontal block of `P_S` is `U diag(1 - x) Uᵀ` with `x_i = sin² θ_i`, the Jacobian of horizontal
  projection is `J = ∏ √(1 - x_i)` and `D(S) = |P_S - P_L|²/2 = ∑ x_i`. Every entry of
  `J δ_ab - P_ab` is at most `min(1, D)` in absolute value, and its square is at most `D`.
  (The principal-angle normal form itself is not proved here; it enters as the hypotheses.)
* `sq_le_of_abs_le_min`: `|e| ≤ min(1, D)` gives `e² ≤ D`, the step used in the bound on `K`.
* `one_line_case`: a line at angle `t` in the plane: `D = sin² t`, `J = |cos t|` and
  `| |cos t| - cos² t | ≤ min(1, sin² t)`.
-/

namespace RicciFlow.MeasureTheory.MomentProjectionError

/-- **Coordinate trace formula.** For vectors `u_r ∈ ℝ^N` (`r < m`) and a matrix `A`,
`∑_r ⟨u_r, A u_r⟩ = ∑_{i,k} P_ik A_ik` where `P_ik = ∑_r (u_r)_i (u_r)_k`.

On the page `A = DX` (so `A_ik = ∂_k X_i`) and the `u_r` form an orthonormal basis of the
tangent plane `S`; then `P = P_S` and the identity reads `div_S X = ∑ P_ik ∂_k X_i`.
No hypothesis on the `u_r` is needed for the algebra. -/
theorem coord_trace {m N : ℕ} (u : Fin m → Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ r, ∑ i, ∑ k, u r i * A i k * u r k = ∑ i, ∑ k, (∑ r, u r i * u r k) * A i k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **The picture in two coordinates.** Let `y` be the horizontal and `z` the vertical
coordinate, `c = cos t`, `s = sin t`, and `u = (c, s)` the unit tangent of a line through
`(y, z)`. Assume `φ` has derivative `φ'(y)` at `y` and `φ'` has derivative `φ''(y)` at `y`.

1. Along the line `λ ↦ (y + λc, z + λs)` the vertical field `(0, φ(y))` has derivative
   `(0, c φ'(y))` (uses the hypothesis on `φ`).
2. The horizontal field `(z φ'(y), 0)` has derivative `(s φ'(y) + z c φ''(y), 0)` (uses the
   hypothesis on `φ'`).
3. Dotting with `u` gives the tangential divergences `c s φ'(y)` and
   `c s φ'(y) + z c² φ''(y)`; their difference is `z c² φ''(y)`.
4. Replacing `t` by `-t` changes the sign of the shared term `c s` and leaves the difference
   unchanged. -/
theorem line_picture (φ φ' φ'' : ℝ → ℝ) (t y z : ℝ) (hφ : HasDerivAt φ (φ' y) y)
    (hφ' : HasDerivAt φ' (φ'' y) y) :
    HasDerivAt (fun l : ℝ => ((0 : ℝ), φ (y + l * Real.cos t)))
        ((0 : ℝ), Real.cos t * φ' y) 0 ∧
      HasDerivAt (fun l : ℝ => ((z + l * Real.sin t) * φ' (y + l * Real.cos t), (0 : ℝ)))
        (Real.sin t * φ' y + z * Real.cos t * φ'' y, (0 : ℝ)) 0 ∧
      0 * Real.cos t + Real.cos t * φ' y * Real.sin t = Real.cos t * Real.sin t * φ' y ∧
      (Real.sin t * φ' y + z * Real.cos t * φ'' y) * Real.cos t + 0 * Real.sin t =
        Real.cos t * Real.sin t * φ' y + z * Real.cos t ^ 2 * φ'' y ∧
      (Real.cos t * Real.sin t * φ' y + z * Real.cos t ^ 2 * φ'' y) -
          Real.cos t * Real.sin t * φ' y = z * Real.cos t ^ 2 * φ'' y ∧
      Real.cos (-t) * Real.sin (-t) = -(Real.cos t * Real.sin t) ∧
      z * Real.cos (-t) ^ 2 * φ'' y = z * Real.cos t ^ 2 * φ'' y := by
  -- the line `λ ↦ y + λ c` has derivative `c` and passes through `y` at `λ = 0`
  have hline : HasDerivAt (fun l : ℝ => y + l * Real.cos t) (Real.cos t) 0 := by
    exact (hasDerivAt_mul_const (Real.cos t)).const_add y
  have hz : HasDerivAt (fun l : ℝ => z + l * Real.sin t) (Real.sin t) 0 := by
    exact (hasDerivAt_mul_const (Real.sin t)).const_add z
  have h1 : HasDerivAt (fun l : ℝ => φ (y + l * Real.cos t)) (φ' y * Real.cos t) 0 :=
    hφ.comp_of_eq (0 : ℝ) hline (by ring)
  have h2 : HasDerivAt (fun l : ℝ => φ' (y + l * Real.cos t)) (φ'' y * Real.cos t) 0 :=
    hφ'.comp_of_eq (0 : ℝ) hline (by ring)
  refine ⟨?_, ?_, by ring, by ring, by ring, by simp, by simp⟩
  · have := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h1
    convert this using 2
    ring
  · have hm := hz.mul h2
    have := hm.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    convert this using 2
    simp only [zero_mul, add_zero]
    ring

/-- **Cancellation of the mixed terms.** Let `P` be a symmetric matrix (on the page, the
projection `P_S`), `s` the set of horizontal indices `a, b`, `ℓ` a vertical index, `g_a = ∂_a φ`
and `H_ab = ∂_ab φ`. The horizontal test gives `∑_a P_aℓ g_a + z ∑_ab P_ab H_ab`; the vertical
test gives `∑_a P_ℓa g_a`. Subtracting, symmetry `P_aℓ = P_ℓa` cancels the first-order mixed
terms and leaves `z ∑_ab P_ab H_ab`. -/
theorem mixed_cancel {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (hP : ∀ i k, P i k = P k i)
    (s : Finset (Fin N)) (ℓ : Fin N) (g : Fin N → ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (z : ℝ) :
    ((∑ a ∈ s, P a ℓ * g a) + z * ∑ a ∈ s, ∑ b ∈ s, P a b * H a b) -
        ∑ a ∈ s, P ℓ a * g a = z * ∑ a ∈ s, ∑ b ∈ s, P a b * H a b := by
  have : ∑ a ∈ s, P a ℓ * g a = ∑ a ∈ s, P ℓ a * g a :=
    Finset.sum_congr rfl fun a _ => by rw [hP a ℓ]
  rw [this]
  ring

/-- Weierstrass product inequality: for numbers `x_k ∈ [0, 1]`,
`1 - ∑ x_k ≤ ∏ (1 - x_k)`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx0 : ∀ k, 0 ≤ x k)
    (hx1 : ∀ k, x k ≤ 1) : 1 - ∑ k ∈ s, x k ≤ ∏ k ∈ s, (1 - x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hP0 : 0 ≤ ∏ k ∈ s, (1 - x k) :=
      Finset.prod_nonneg fun k _ => by linarith [hx1 k]
    have hP1 : ∏ k ∈ s, (1 - x k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => by linarith [hx1 k]) fun k _ => by linarith [hx0 k]
    nlinarith [hx0 a, hx1 a]

/-- **Projection error in principal-angle coordinates.** Let `x_k ∈ [0, 1]` (on the page
`x_k = sin² θ_k` for the principal angles `θ_k` between `S` and the horizontal plane `L`), let
`J = ∏ √(1 - x_k)` (the Jacobian of horizontal projection) and `D = ∑ x_k` (`= |P_S - P_L|²/2`).
Then for every `i`, `|J - (1 - x_i)| ≤ min(1, D)`.

Upper side: `J ≤ √(1 - x_i) ≤ 1`, so `J - (1 - x_i) ≤ x_i ≤ D`. Lower side:
`J ≥ ∏ (1 - x_k) ≥ 1 - D`, so `(1 - x_i) - J ≤ D`. Both numbers lie in `[0, 1]`, so the
difference is at most `1`. The hypothesis `x_k ≤ 1` keeps the square roots real; `0 ≤ x_k` is
needed for `D ≥ x_i`. -/
theorem diag_error_le {m : ℕ} (x : Fin m → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1)
    (i : Fin m) : |(∏ k, Real.sqrt (1 - x k)) - (1 - x i)| ≤ min 1 (∑ k, x k) := by
  classical
  have hsq0 : ∀ k, 0 ≤ Real.sqrt (1 - x k) := fun k => Real.sqrt_nonneg _
  have hsq1 : ∀ k, Real.sqrt (1 - x k) ≤ 1 := fun k => Real.sqrt_le_one.mpr (by linarith [hx0 k])
  have hge : ∀ k, 1 - x k ≤ Real.sqrt (1 - x k) := fun k => by
    have h0 : 0 ≤ 1 - x k := by linarith [hx1 k]
    rw [Real.le_sqrt h0 h0]
    nlinarith [hx0 k]
  set J := ∏ k, Real.sqrt (1 - x k) with hJ
  have hJ0 : 0 ≤ J := Finset.prod_nonneg fun k _ => hsq0 k
  -- `J = √(1 - x_i) · ∏_{k ≠ i} √(1 - x_k) ≤ √(1 - x_i)`
  have hJi : J ≤ Real.sqrt (1 - x i) := by
    rw [hJ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have : ∏ k ∈ Finset.univ.erase i, Real.sqrt (1 - x k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => hsq0 k) fun k _ => hsq1 k
    nlinarith [hsq0 i, Finset.prod_nonneg fun k (_ : k ∈ Finset.univ.erase i) => hsq0 k]
  have hJlow : 1 - ∑ k, x k ≤ J :=
    (one_sub_sum_le_prod Finset.univ x hx0 hx1).trans
      (Finset.prod_le_prod₀ (fun k _ => by linarith [hx1 k]) fun k _ => hge k)
  have hxi : x i ≤ ∑ k, x k :=
    Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_univ i)
  have hJ1 : J ≤ 1 := hJi.trans (hsq1 i)
  have hlow : (1 - x i) - J ≤ min 1 (∑ k, x k) :=
    le_min (by linarith [hx0 i]) (by linarith [hx0 i])
  rw [abs_le]
  exact ⟨by linarith, le_min (by linarith [hx1 i]) (by linarith)⟩

/-- **Entries of a rotated diagonal matrix.** If `U Uᵀ = 1` (the rows of `U` are orthonormal)
and `|λ_i| ≤ B` for all `i`, then every entry of `U diag(λ) Uᵀ` has absolute value at most `B`.

Indeed `(U diag(λ) Uᵀ)_ab = ∑_i U_ai U_bi λ_i`, and
`∑_i |U_ai| |U_bi| ≤ ∑_i (U_ai² + U_bi²)/2 = 1` because rows `a` and `b` are unit vectors. -/
theorem rotated_entry_le {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hU : U * U.transpose = 1)
    (lam : Fin m → ℝ) (B : ℝ) (hB : ∀ i, |lam i| ≤ B) (a b : Fin m) :
    |(U * Matrix.diagonal lam * U.transpose) a b| ≤ B := by
  have hrow : ∀ a, ∑ i, U a i ^ 2 = 1 := fun a => by
    have := congrFun (congrFun hU a) a
    simpa [Matrix.mul_apply, sq] using this
  have hentry : (U * Matrix.diagonal lam * U.transpose) a b = ∑ i, U a i * lam i * U b i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hB0 : ∀ i, 0 ≤ B := fun i => (abs_nonneg _).trans (hB i)
  rw [hentry]
  calc |∑ i, U a i * lam i * U b i|
      ≤ ∑ i, |U a i * lam i * U b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B * (1 / 2 * (U a i ^ 2 + U b i ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |U a i| * |U b i| ≤ 1 / 2 * (U a i ^ 2 + U b i ^ 2) := by
          nlinarith [sq_abs (U a i), sq_abs (U b i), sq_nonneg (|U a i| - |U b i|)]
        have h2 : 0 ≤ |U a i| * |U b i| := by positivity
        nlinarith [hB i, abs_nonneg (lam i)]
    _ = B := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hrow a, hrow b]
        ring

/-- **Square of the projection error.** If `|e| ≤ min(1, D)` then `e² ≤ D`: one bound on each
factor, `e² = |e| |e| ≤ 1 · D`. -/
theorem sq_le_of_abs_le_min {D e : ℝ} (h : |e| ≤ min 1 D) : e ^ 2 ≤ D := by
  have h1 : |e| ≤ 1 := h.trans (min_le_left _ _)
  have hD : |e| ≤ D := h.trans (min_le_right _ _)
  rw [← sq_abs]
  nlinarith [abs_nonneg e]

/-- **Projection error `J(S) δ_ab - P_ab`.** Let `U` have orthonormal rows (`U Uᵀ = 1`) and
`x_k ∈ [0, 1]`. Put `P = U diag(1 - x) Uᵀ` (on the page the horizontal block of `P_S`, with
`x_k = sin² θ_k` for the principal angles), `J = ∏ √(1 - x_k)` and `D = ∑ x_k`. Then for all
`a, b`,
`|J δ_ab - P_ab| ≤ min(1, D)` and `(J δ_ab - P_ab)² ≤ D`.

Since `U Uᵀ = 1`, `J δ_ab - P_ab` is the `(a, b)` entry of `U diag(J - (1 - x)) Uᵀ`; apply
`rotated_entry_le` with the bound `diag_error_le`, then `sq_le_of_abs_le_min`. -/
theorem projection_error_le {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hU : U * U.transpose = 1)
    (x : Fin m → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1) (a b : Fin m) :
    |(∏ k, Real.sqrt (1 - x k)) * (1 : Matrix (Fin m) (Fin m) ℝ) a b -
        (U * Matrix.diagonal (fun k => 1 - x k) * U.transpose) a b| ≤ min 1 (∑ k, x k) ∧
      ((∏ k, Real.sqrt (1 - x k)) * (1 : Matrix (Fin m) (Fin m) ℝ) a b -
        (U * Matrix.diagonal (fun k => 1 - x k) * U.transpose) a b) ^ 2 ≤ ∑ k, x k := by
  set J := ∏ k, Real.sqrt (1 - x k)
  have hkey : J * (1 : Matrix (Fin m) (Fin m) ℝ) a b -
      (U * Matrix.diagonal (fun k => 1 - x k) * U.transpose) a b =
      (U * Matrix.diagonal (fun k => J - (1 - x k)) * U.transpose) a b := by
    have hJ : J • (1 : Matrix (Fin m) (Fin m) ℝ) =
        U * Matrix.diagonal (fun _ => J) * U.transpose := by
      rw [show Matrix.diagonal (fun _ : Fin m => J) = J • (1 : Matrix (Fin m) (Fin m) ℝ) by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    have hsub : Matrix.diagonal (fun k => J - (1 - x k)) =
        Matrix.diagonal (fun _ => J) - Matrix.diagonal (fun k => 1 - x k) := by
      ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul, ← hJ]
    simp
  have h := rotated_entry_le U hU (fun k => J - (1 - x k)) _ (diag_error_le x hx0 hx1) a b
  rw [← hkey] at h
  exact ⟨h, sq_le_of_abs_le_min h⟩

/-- **One line in the plane.** For the line at angle `t` in `ℝ²`, with `c = cos t`,
`s = sin t`, the projection is `P_S = !![c², cs; cs, s²]` and the horizontal line has
`P_L = !![1, 0; 0, 0]`. Then
`D = |P_S - P_L|² / 2 = s²`, the Jacobian `J = √(1 - s²)` of horizontal projection equals `|c|`,
and the projection error satisfies `| |c| - c² | ≤ min(1, s²)`. -/
theorem one_line_case (t : ℝ) :
    (∑ i : Fin 2, ∑ k : Fin 2,
        ((!![Real.cos t ^ 2, Real.cos t * Real.sin t; Real.cos t * Real.sin t, Real.sin t ^ 2] :
            Matrix (Fin 2) (Fin 2) ℝ) i k -
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i k) ^ 2) / 2 = Real.sin t ^ 2 ∧
      Real.sqrt (1 - Real.sin t ^ 2) = |Real.cos t| ∧
      |(|Real.cos t| - Real.cos t ^ 2)| ≤ min 1 (Real.sin t ^ 2) := by
  have hcs := Real.sin_sq_add_cos_sq t
  have hJ : Real.sqrt (1 - Real.sin t ^ 2) = |Real.cos t| := by
    rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine ⟨?_, hJ, ?_⟩
  · simp [Fin.sum_univ_two]
    nlinarith [hcs]
  · have h := diag_error_le (m := 1) (fun _ => Real.sin t ^ 2) (fun _ => sq_nonneg _)
      (fun _ => by nlinarith [hcs, sq_nonneg (Real.cos t)]) 0
    simpa [Real.sqrt_sq_eq_abs, show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith] using h

end RicciFlow.MeasureTheory.MomentProjectionError
