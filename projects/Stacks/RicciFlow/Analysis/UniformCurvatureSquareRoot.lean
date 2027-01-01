/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Scalar steps of a time-independent curvature bound for Kähler–Ricci flow

Source: Foundations, Kähler–Ricci flow, "A curvature bound independent of time"
(`foundations/kahler-ricci-flow/uniform-curvature.html`, items `#scaling`, `#finish`,
`#two-inequalities`, `#transfer-maximum`).

Let `g(t)`, `t ≥ 0`, be a smooth family of Kähler metrics on a compact complex manifold without
boundary, with `g₀ = g(0)`. The page proves that if `g` is a normalized Kähler–Ricci flow
`∂ₜ g = -2 (Ric + g)` (`#uniform-theorem`), or an unnormalized flow `∂ₜ g = -2 Ric`
(`#ordinary-flow`), and `C⁻¹ g₀ ≤ g(t) ≤ C g₀` for some `C ≥ 1` and all `t ≥ 0`, then the
curvature is bounded independently of time. Compactness is needed: metric comparison alone does
not bound curvature. On the region `|z|² > 1` of `ℂ²`, the radial Kähler potential with
derivative `p(s) = √(1 - s⁻²)` in `s = |z|²` gives a metric with eigenvalues `p` and `1/p`. Its
determinant is one, so it is a stationary unnormalized flow, yet its curvature is unbounded as
`s ↓ 1`. Throughout, `L = ∂ₜ - Δ` with the real Laplacian, `U = |Rm|²` is the
squared curvature norm, `N = |∇Rm|²`, and `W` is a bounded sum of localized connection squares
with `L W ≤ C₄ - U / 4`. This file proves the real-number steps of that argument. The geometric
evolution inequalities themselves (the curvature evolution, `L W ≤ C₄ - U / 4`, the maximum
principle on `M × [0, T]`) are inputs and are **not proved here**.

* Scaling (`#scaling`, `#finish`). Replacing `g` by `g_s = e^{-2s} g` multiplies a tensor norm
  by one factor `e^{-2s}` per metric and `e^{2s}` per inverse metric. We prove
  `e^{4s} e^{-2s} = e^{2s}` (for `|A|²`) and `e^{-2s} (e^{2s})³ = e^{4s}` (for `|Rm|²`), the
  derivatives `2 P`, `-2 H`, `4 U` at `s = 0` of `e^{2s} P`, `e^{-2s} H`, `e^{4s} U`, and that
  the matrix product `G⁻¹ D` (the shape of the Christoffel symbols `G⁻¹ ∂G`) is unchanged when
  both `G` and `D` are multiplied by `e^{-2s}`.
* Square root (`#finish`; the `8U` case in `#two-inequalities`). For `F = √(1 + U)`, the
  one-variable chain rule gives
  `F' = u' / (2F)` and `F'' = u'' / (2F) - (u')² / (4F³)`; hence, with `L = ∂ₜ - Δ`, the
  gradient term enters `L F` with a plus sign: `L F = L U / (2F) + |dU|² / (4F³)` (this last
  identity for the operator `L` on a manifold is **not proved here**; we prove the
  one-variable derivatives). From `L U ≤ -2N + 16 U^{3/2} + 4U` and `|dU|² ≤ 4 U N` we prove
  `L U / (2F) + |dU|² / (4F³) ≤ 10 U`; without the normalization term `4U`, the bound is `8U`.
* Coefficients (`#finish`, `#two-inequalities`). From `L F ≤ 10 U` and `L W ≤ C₄ - U / 4`,
  `L F + b L W ≤ b C₄ + (10 - b/4) U` for `b ≥ 0`; the coefficient is negative exactly when
  `b > 40`; at `b = 48` the bound is `48 C₄ - 2U`, and for the unnormalized flow (`L G ≤ 8U`)
  it is `48 C₄ - 4U`.
* Maximum point and transfer (`#finish`, `#transfer-maximum`). If `0 ≤ 48 C₄ - 2U` then
  `U ≤ 24 C₄` and `√(1 + U) ≤ √(1 + 24 C₄)` (unnormalized: `U ≤ 12 C₄`). If `F + 48 W` is
  largest at `q`, `0 ≤ W ≤ C₃` and `F(q) ≤ K`, then `|Rm|(p) = √(U(p)) ≤ K + 48 C₃`.

The page text conversion shows "Put F=1+U" and "We used F≥U"; the page's MathML has square
roots there, `F = √(1 + U)` and `F ≥ √U`, which is what is used here.
-/

namespace RicciFlow.Analysis.UniformCurvatureSquareRoot

/-! ### Scaling of the metric -/

/-- Scale factor of `P = |A|²_g` under `g_s = e^{-2s} g`: the connection difference `A` is
unchanged, its two input slots contribute two inverse metrics (`e^{2s}` each) and its output
slot one metric (`e^{-2s}`), so the total factor is `e^{4s} e^{-2s} = e^{2s}`. -/
theorem connection_scale_exp (s : ℝ) :
    Real.exp (4 * s) * Real.exp (-2 * s) = Real.exp (2 * s) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Scale factor of `U = |Rm|²_g` under `g_s = e^{-2s} g`: the `(1,3)` curvature tensor is
unchanged, and its squared norm uses one metric (`e^{-2s}`) and three inverse metrics
(`e^{2s}` each), so `U(g_s) = e^{-2s} (e^{2s})³ U = e^{4s} U`. -/
theorem curvature_scale_exp (s : ℝ) :
    Real.exp (-2 * s) * Real.exp (2 * s) ^ 3 = Real.exp (4 * s) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Derivative at `s = 0` of a quantity scaled by `e^{ks}`: `d/ds (e^{ks} Q) = k Q` at `0`. -/
private theorem hasDerivAt_exp_mul_scale (k Q : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s) * Q) (k * Q) 0 := by
  have h : HasDerivAt (fun s => Real.exp (k * s) * Q) (Real.exp (k * 0) * (k * 1) * Q) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul k).exp).mul_const Q
  rwa [mul_zero, Real.exp_zero, one_mul, mul_one] at h

/-- The rates added by the normalization term `-2g`. Differentiating the scaled quantities
`e^{2s} P` (for `P = |A|²`), `e^{-2s} H` (for `H = tr_h g`) and `e^{4s} U` (for `U = |Rm|²`) at
`s = 0` gives `2P`, `-2H` and `4U`. No hypothesis on `P`, `H`, `U` is needed. -/
theorem normalization_rates (P H U : ℝ) :
    HasDerivAt (fun s => Real.exp (2 * s) * P) (2 * P) 0 ∧
      HasDerivAt (fun s => Real.exp (-2 * s) * H) (-2 * H) 0 ∧
      HasDerivAt (fun s => Real.exp (4 * s) * U) (4 * U) 0 := by
  exact ⟨hasDerivAt_exp_mul_scale 2 P, hasDerivAt_exp_mul_scale (-2) H,
    hasDerivAt_exp_mul_scale 4 U⟩

/-- The Christoffel symbols `G⁻¹ ∂G` do not change under `g_s = e^{-2s} g`: multiplying the
metric matrix `G` and its derivative matrix `D = ∂G` by the same constant `e^{-2s}` leaves
`G⁻¹ D` unchanged. The identity holds for every square matrix `G` (in the application `G` is
invertible; for singular `G` both sides are `0` by Mathlib's convention `G⁻¹ = 0`). -/
theorem christoffel_scale_invariant {n : ℕ} (s : ℝ) (G D : Matrix (Fin n) (Fin n) ℝ) :
    (Real.exp (-2 * s) • G)⁻¹ * (Real.exp (-2 * s) • D) = G⁻¹ * D := by
  have hc : Real.exp (-2 * s) ≠ 0 := (Real.exp_pos _).ne'
  by_cases hG : IsUnit G.det
  · let _ : Invertible (Real.exp (-2 * s)) := invertibleOfNonzero hc
    rw [Matrix.inv_smul (k := Real.exp (-2 * s)) (h := hG), smul_mul_assoc, mul_smul_comm,
      smul_smul, invOf_mul_self, one_smul]
  · have hG' : ¬IsUnit (Real.exp (-2 * s) • G).det := by
      rw [isUnit_iff_ne_zero, not_not] at hG ⊢
      rw [Matrix.det_smul, hG, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hG, Matrix.nonsing_inv_apply_not_isUnit _ hG',
      Matrix.zero_mul, Matrix.zero_mul]

/-! ### The square root `F = √(1 + U)` -/

/-- The chain rule behind `L F = L U / (2F) + |dU|² / (4F³)` for `F = √(1 + U)`, in one
variable. Let `u` have derivative `du x` at `x`, let `du` have derivative `d2` at `x`, and
assume `1 + u x > 0` (so `F = √(1 + u x) > 0`). Then `√(1 + u)` has derivative
`du x / (2F)` at `x`, and the function `y ↦ du y / (2 √(1 + u y))` has derivative
`d2 / (2F) - (du x)² / (4F³)` at `x`. When `du y` is the derivative of `u` at every `y` near
`x` (not assumed here), that function is the derivative of `√(1 + u)` near `x`, so the second
derivative carries `-(u')² / (4F³)`; applied to `-Δ` in `L = ∂ₜ - Δ` this becomes
`+|dU|² / (4F³)` (the manifold version is not proved here). -/
theorem sqrt_one_add_chain_rule {u du : ℝ → ℝ} {d2 x : ℝ} (hu : HasDerivAt u (du x) x)
    (hdu : HasDerivAt du d2 x) (hpos : 0 < 1 + u x) :
    HasDerivAt (fun y => Real.sqrt (1 + u y)) (du x / (2 * Real.sqrt (1 + u x))) x ∧
      HasDerivAt (fun y => du y / (2 * Real.sqrt (1 + u y)))
        (d2 / (2 * Real.sqrt (1 + u x)) - du x ^ 2 / (4 * Real.sqrt (1 + u x) ^ 3)) x := by
  have hF : 0 < Real.sqrt (1 + u x) := Real.sqrt_pos.mpr hpos
  have hs : HasDerivAt (fun y => Real.sqrt (1 + u y)) (du x / (2 * Real.sqrt (1 + u x))) x :=
    (hu.const_add 1).sqrt hpos.ne'
  refine ⟨hs, ?_⟩
  have h2 := hdu.div (hs.const_mul 2) (mul_pos two_pos hF).ne'
  convert h2 using 1
  field_simp
  ring

/-- For `U ≥ 0`, the real power `U ^ (3/2)` equals `U √U`. -/
private theorem rpow_three_halves {U : ℝ} (hU : 0 ≤ U) :
    U ^ (3 / 2 : ℝ) = U * Real.sqrt U := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hU (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- Common form of the square-root step, with normalization rate `2 a U` (`a = 2` normalized,
`a = 0` unnormalized) and `U^{3/2}` written as `U √U`. With `F = √(1 + U)`, the bound
`L U / (2F) + |dU|² / (4F³) ≤ 8U + aU` follows after multiplying by `4F³ > 0`: the `N` terms
give `-4N(1 + U) + 4UN = -4N ≤ 0` (`F² = 1 + U`), `U √U F² ≤ U F³` (`√U ≤ F`) and
`a U F² ≤ a U F³` (`1 ≤ F`, `a U ≥ 0`). -/
private theorem sqrt_bound_aux {U N LU dU2 a : ℝ} (hU : 0 ≤ U) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (hdU : dU2 ≤ 4 * U * N) (hLU : LU ≤ -2 * N + 16 * (U * Real.sqrt U) + 2 * a * U) :
    LU / (2 * Real.sqrt (1 + U)) + dU2 / (4 * Real.sqrt (1 + U) ^ 3) ≤ 8 * U + a * U := by
  set F := Real.sqrt (1 + U) with hFdef
  have hF1 : 1 ≤ F := Real.one_le_sqrt.mpr (by linarith)
  have hF0 : 0 < F := by linarith
  have hF2 : F ^ 2 = 1 + U := Real.sq_sqrt (by linarith)
  have hsU : Real.sqrt U ≤ F := Real.sqrt_le_sqrt (by linarith)
  have e : LU / (2 * F) + dU2 / (4 * F ^ 3) = (2 * F ^ 2 * LU + dU2) / (4 * F ^ 3) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : F ^ 2 * LU ≤ F ^ 2 * (-2 * N + 16 * (U * Real.sqrt U) + 2 * a * U) :=
    mul_le_mul_of_nonneg_left hLU (sq_nonneg F)
  have hFN : F ^ 2 * N = N + U * N := by rw [hF2]; ring
  have h2 : U * Real.sqrt U * F ^ 2 ≤ U * F * F ^ 2 := by
    have : U * Real.sqrt U ≤ U * F := mul_le_mul_of_nonneg_left hsU hU
    exact mul_le_mul_of_nonneg_right this (sq_nonneg F)
  have h3 : a * U * F ^ 2 ≤ a * U * F ^ 3 := by
    have hF23 : F ^ 2 ≤ F ^ 3 := by
      have : F ^ 2 * 1 ≤ F ^ 2 * F := mul_le_mul_of_nonneg_left hF1 (sq_nonneg F)
      nlinarith
    exact mul_le_mul_of_nonneg_left hF23 (mul_nonneg ha hU)
  nlinarith

/-- The square-root step for the normalized flow. Here `U = |Rm|² ≥ 0`, `N = |∇Rm|² ≥ 0`,
`LU` is the value of `L U`, `dU2` the value of `|dU|²`, and `F = √(1 + U)`. Assume the Kato
type bound `|dU|² ≤ 4 U N` and the normalized curvature evolution inequality
`L U ≤ -2N + 16 U^{3/2} + 4U` (the extra `4U` is the normalization rate). Then
`L U / (2F) + |dU|² / (4F³) ≤ 10 U`. The two `N` terms combine to `-N / F³ ≤ 0` because
`F² - U = 1` and `N ≥ 0`; `8 U^{3/2} / F ≤ 8U` uses `F ≥ √U`; `2U / F ≤ 2U` uses `F ≥ 1` and
`U ≥ 0`. -/
theorem normalized_sqrt_bound {U N LU dU2 : ℝ} (hU : 0 ≤ U) (hN : 0 ≤ N)
    (hdU : dU2 ≤ 4 * U * N) (hLU : LU ≤ -2 * N + 16 * U ^ (3 / 2 : ℝ) + 4 * U) :
    LU / (2 * Real.sqrt (1 + U)) + dU2 / (4 * Real.sqrt (1 + U) ^ 3) ≤ 10 * U := by
  have h := sqrt_bound_aux (LU := LU) (a := 2) hU hN (by norm_num) hdU
    (by rw [← rpow_three_halves hU]; linarith)
  linarith

/-- The square-root step for the unnormalized flow `∂ₜ g = -2 Ric`. With the notation of
`normalized_sqrt_bound` and `G = √(1 + U)`, the bounds `|dU|² ≤ 4 U N` and
`L U ≤ -2N + 16 U^{3/2}` give `L U / (2G) + |dU|² / (4G³) ≤ 8 U`. -/
theorem unnormalized_sqrt_bound {U N LU dU2 : ℝ} (hU : 0 ≤ U) (hN : 0 ≤ N)
    (hdU : dU2 ≤ 4 * U * N) (hLU : LU ≤ -2 * N + 16 * U ^ (3 / 2 : ℝ)) :
    LU / (2 * Real.sqrt (1 + U)) + dU2 / (4 * Real.sqrt (1 + U) ^ 3) ≤ 8 * U := by
  have h := sqrt_bound_aux (LU := LU) (a := 0) hU hN le_rfl hdU
    (by rw [← rpow_three_halves hU]; linarith)
  linarith

/-! ### The weight of the connection estimate -/

/-- Adding `b` copies of the connection estimate. If `L F ≤ 10 U` and `L W ≤ C₄ - U / 4`
(values `LF`, `LW` at one point) and `b ≥ 0`, then
`L F + b L W ≤ b C₄ + (10 - b / 4) U`. The hypothesis `b ≥ 0` is used to multiply the
connection inequality by `b`. -/
theorem weighted_sum_bound {U C₄ LF LW b : ℝ} (hb : 0 ≤ b) (hF : LF ≤ 10 * U)
    (hW : LW ≤ C₄ - U / 4) :
    LF + b * LW ≤ b * C₄ + (10 - b / 4) * U := by
  nlinarith [mul_le_mul_of_nonneg_left hW hb]

/-- The coefficient `10 - b / 4` of `U` in `weighted_sum_bound` is negative exactly when
`b > 40`, as the page says. In particular the weight `32` (our comparison, not the page's)
does not work for the normalized flow. -/
theorem coefficient_neg_iff (b : ℝ) : 10 - b / 4 < 0 ↔ 40 < b := by
  constructor <;> intro h <;> linarith

/-- The weight `48` for the normalized flow: from `L F ≤ 10 U` and `L W ≤ C₄ - U / 4`,
`L (F + 48 W) ≤ 48 C₄ - 2U`. -/
theorem normalized_weighted_bound {U C₄ LF LW : ℝ} (hF : LF ≤ 10 * U)
    (hW : LW ≤ C₄ - U / 4) :
    LF + 48 * LW ≤ 48 * C₄ - 2 * U := by
  linarith

/-- The weight `48` for the unnormalized flow: from `L G ≤ 8 U` and `L W ≤ C₄ - U / 4`,
`L (G + 48 W) ≤ 8U + 48 C₄ - 12 U = 48 C₄ - 4U`. -/
theorem unnormalized_weighted_bound {U C₄ LG LW : ℝ} (hG : LG ≤ 8 * U)
    (hW : LW ≤ C₄ - U / 4) :
    LG + 48 * LW ≤ 48 * C₄ - 4 * U := by
  linarith

/-! ### The maximum point and the transfer to every point -/

/-- The maximum-point bound for the normalized flow. At a positive-time maximum `q` of
`F + 48 W` the derivative tests give `0 ≤ L (F + 48 W)(q)` (value `Lq`); with
`L (F + 48 W)(q) ≤ 48 C₄ - 2 U(q)` this gives `U(q) ≤ 24 C₄` and
`F(q) = √(1 + U(q)) ≤ √(1 + 24 C₄)`. -/
theorem normalized_maximum_bound {U C₄ Lq : ℝ} (h0 : 0 ≤ Lq) (hL : Lq ≤ 48 * C₄ - 2 * U) :
    U ≤ 24 * C₄ ∧ Real.sqrt (1 + U) ≤ Real.sqrt (1 + 24 * C₄) := by
  have hU : U ≤ 24 * C₄ := by linarith
  exact ⟨hU, Real.sqrt_le_sqrt (by linarith)⟩

/-- The maximum-point bound for the unnormalized flow: from `0 ≤ Lq ≤ 48 C₄ - 4 U(q)`,
`U(q) ≤ 12 C₄` and `G(q) = √(1 + U(q)) ≤ √(1 + 12 C₄)`. -/
theorem unnormalized_maximum_bound {U C₄ Lq : ℝ} (h0 : 0 ≤ Lq)
    (hL : Lq ≤ 48 * C₄ - 4 * U) :
    U ≤ 12 * C₄ ∧ Real.sqrt (1 + U) ≤ Real.sqrt (1 + 12 * C₄) := by
  have hU : U ≤ 12 * C₄ := by linarith
  exact ⟨hU, Real.sqrt_le_sqrt (by linarith)⟩

/-- From one maximum to every point. Let `Up = U(p)`, `Uq = U(q)`, `Wp = W(p)`, `Wq = W(q)`.
If `F + 48 W` (with `F = √(1 + U)`) is at least as large at `q` as at `p`, `0 ≤ W(p)`,
`W(q) ≤ C₃` and `F(q) ≤ K`, then `|Rm|(p) = √(U(p)) ≤ K + 48 C₃`. The chain is
`√Up ≤ √(1 + Up) ≤ F(p) + 48 W(p) ≤ F(q) + 48 W(q) ≤ K + 48 C₃`; `0 ≤ W(p)` is used in the
second step and `W(q) ≤ C₃` in the last. -/
theorem transfer_bound {Up Uq Wp Wq C₃ K : ℝ} (hWp : 0 ≤ Wp) (hWq : Wq ≤ C₃)
    (hmax : Real.sqrt (1 + Up) + 48 * Wp ≤ Real.sqrt (1 + Uq) + 48 * Wq)
    (hK : Real.sqrt (1 + Uq) ≤ K) :
    Real.sqrt Up ≤ K + 48 * C₃ := by
  have h : Real.sqrt Up ≤ Real.sqrt (1 + Up) := Real.sqrt_le_sqrt (by linarith)
  linarith

end RicciFlow.Analysis.UniformCurvatureSquareRoot
