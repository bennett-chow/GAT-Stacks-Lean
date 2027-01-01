/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The area factor of a tilted plane on the shrinking product `S² × S¹`

Source: `/geometric-measure-theory/slice-variation.html` ("Metric variation of area for a
whole sweepout", Chapter 14 §3), the fold-out `#cylinder` ("Calculate the example on the
shrinking product"), the figure `#fixed-plane`, and the Gram-matrix step of the section `#proof`.

**The example.** Under Ricci flow the product of a unit sphere and a circle has metric
`g(h) = (1 - 2h) g_{S²} + dθ²`: the sphere shrinks and the circle keeps its length. In a
`g(0)`-orthonormal frame `e₁, e₂` (sphere) and `e₃` (circle) this metric is the diagonal matrix
`shrinkingMetric h = diag(1 - 2h, 1 - 2h, 1)`. Tilt the plane `P` spanned by `e₁` and
`cos b e₂ + sin b e₃` by the angle `b`. The two spanning vectors are the columns of
`tiltFrame b`. They stay `g(h)`-orthogonal, with squared lengths `1 - 2h` and `1 - 2h cos² b`
(`tiltFrame_gram`). The area factor of the unit square spanned by them is therefore
`J_h = √((1 - 2h)(1 - 2h cos² b))` (`areaFactor`, `areaFactor_eq_sqrt_det_gram`). Its tangent
line at `h = 0` is `L_h = 1 - h(1 + cos² b)` (`linearFactor`). The slope
`Φ = -(1 + cos² b)` (`hasDerivAt_areaFactor`) equals `½ tr_P ġ` for `ġ = diag(-2, -2, 0)` by a
hand computation on the basis of `tiltFrame`; that trace identity is not stated in Lean.

**What is proved.**
* `linearFactor_sq_sub`, `linearFactor_sq_sub_areaFactor_sq`: `L_h² - J_h² = h² sin⁴ b`
  (the second for `h ≤ 1/2`, where the radicand is nonnegative).
* For `0 ≤ h ≤ 2/5`: `J_h ≥ 1 - 2h` and `L_h ≥ 1 - 2h`, and `0 ≤ L_h - J_h ≤ (5/2) h²`
  for every tilt `b` (`linearFactor_sub_areaFactor_bounds`); equivalently
  `|J_h - 1 - hΦ| ≤ (5/2) h²` (`abs_areaFactor_sub_linear_le`). The tangent line never
  underestimates the area factor. The constant `5/2` is the page's; it is not sharp (sampled
  maximum of `(L_h - J_h)/h²` on this range is about `0.955`; not proved here).
* The two extreme tilts: `J_h = 1 - 2h` at `b = 0` (`areaFactor_zero_tilt`, for `h ≤ 1/2`) and
  `J_h = √(1 - 2h)` at `b = π/2` (`areaFactor_right_tilt`), with derivatives `-2` and `-1` at
  `h = 0`. The page concludes that a measure on positions alone cannot record the rate of change
  of area; only the two different rates are proved here.
* The widget readout at `h = 1/4`, `b = π/4` (slider value 100 of 160 on the range `[0, 0.4]`):
  `J = √(3/8)`, `L = 5/8`, and `0.01262 < L - J < 0.01263` (`widget_values`).
* The Gram step of `#proof`: `det(Bᵀ G B) = (det B)² det G`, hence
  `√det(Bᵀ G B) = |det B| √det G` for every square `B` and `G`, and conjugation by an
  orthogonal matrix leaves `det G` unchanged (`det_orthogonal_conj`). These are matrix facts;
  independence of `J_h` from the orthonormal basis of `P` is the page's reading of them.

The uniform first-order expansion `|A_{g(τ+h)}(f) - A_g(f) - h V_f(Φ)| ≤ C h² A_g(f)` of the
page's boxed item `#theorem`, the compactness of the plane bundle and the varifold `V_f` are
not proved here.
-/

namespace RicciFlow.MeasureTheory.TiltedPlaneAreaFactor

open Matrix

/-- The exact area factor `J_h = √((1 - 2h)(1 - 2h cos² b))` of the plane tilted by the angle
`b` toward the circle factor, at time `h` of Ricci flow on the product of a unit sphere and a
circle. It is defined by the closed formula; its identification with `√det` of the Gram matrix
of the frame `tiltFrame b` under `shrinkingMetric h` is `areaFactor_eq_sqrt_det_gram`.
For `h > 1/2` the radicand may be negative, and `Real.sqrt` then returns `0`. -/
noncomputable def areaFactor (h b : ℝ) : ℝ :=
  √((1 - 2 * h) * (1 - 2 * h * Real.cos b ^ 2))

/-- The linear approximation `L_h = 1 - h(1 + cos² b) = 1 + hΦ` of the area factor at `h = 0`,
with slope `Φ = -(1 + cos² b)`. -/
noncomputable def linearFactor (h b : ℝ) : ℝ :=
  1 - h * (1 + Real.cos b ^ 2)

/-- The `3 × 2` matrix whose columns are `e₁` and `cos b e₂ + sin b e₃`, written in the
`g(0)`-orthonormal frame `e₁, e₂` (sphere), `e₃` (circle). -/
noncomputable def tiltFrame (b : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, Real.cos b; 0, Real.sin b]

/-- The Gram matrix `diag(1 - 2h, 1 - 2h, 1)` of the Ricci-flow metric `g(h)` on the product of
a unit sphere and a circle, in the `g(0)`-orthonormal frame `e₁, e₂, e₃`. -/
noncomputable def shrinkingMetric (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 - 2 * h, 1 - 2 * h, 1]

/-- The radicand of `areaFactor` is nonnegative for `h ≤ 1/2`: the first factor is `1 - 2h ≥ 0`,
and the second is at least `1 - 2h` when `h ≥ 0` and at least `1` when `h < 0`
(using `0 ≤ cos² b ≤ 1`). -/
theorem radicand_nonneg {h : ℝ} (hh : h ≤ 1 / 2) (b : ℝ) :
    0 ≤ (1 - 2 * h) * (1 - 2 * h * Real.cos b ^ 2) := by
  have hc0 : 0 ≤ Real.cos b ^ 2 := sq_nonneg _
  have hc1 : Real.cos b ^ 2 ≤ 1 := Real.cos_sq_le_one b
  have h2 : 0 ≤ 1 - 2 * h * Real.cos b ^ 2 := by
    rcases le_or_gt 0 h with h0 | h0
    · have := mul_le_of_le_one_right h0 hc1
      linarith
    · nlinarith [mul_nonneg (neg_nonneg.2 h0.le) hc0]
  exact mul_nonneg (by linarith) h2

/-- The squares differ by `h² sin⁴ b`: the constant and linear terms cancel, and
`(1 + cos² b)² - 4 cos² b = (1 - cos² b)² = sin⁴ b`. This holds for all real `h` and `b`. -/
theorem linearFactor_sq_sub (h b : ℝ) :
    linearFactor h b ^ 2 - (1 - 2 * h) * (1 - 2 * h * Real.cos b ^ 2) =
      h ^ 2 * Real.sin b ^ 4 := by
  unfold linearFactor
  rw [show Real.sin b ^ 4 = (1 - Real.cos b ^ 2) ^ 2 by rw [← Real.sin_sq]; ring]
  ring

/-- For `h ≤ 1/2` the radicand is nonnegative (`radicand_nonneg`), so `J_h² = (1 - 2h)(1 - 2h
cos² b)`. -/
theorem areaFactor_sq {h : ℝ} (hh : h ≤ 1 / 2) (b : ℝ) :
    areaFactor h b ^ 2 = (1 - 2 * h) * (1 - 2 * h * Real.cos b ^ 2) :=
  Real.sq_sqrt (radicand_nonneg hh b)

/-- `L_h² - J_h² = h² sin⁴ b` for `h ≤ 1/2` (`areaFactor_sq` and `linearFactor_sq_sub`). -/
theorem linearFactor_sq_sub_areaFactor_sq {h : ℝ} (hh : h ≤ 1 / 2) (b : ℝ) :
    linearFactor h b ^ 2 - areaFactor h b ^ 2 = h ^ 2 * Real.sin b ^ 4 := by
  rw [areaFactor_sq hh]
  exact linearFactor_sq_sub h b

/-- For `0 ≤ h ≤ 1/2`, `J_h ≥ 1 - 2h`: the second factor `1 - 2h cos² b` is at least `1 - 2h`
because `h ≥ 0` and `cos² b ≤ 1`, and the first is `1 - 2h ≥ 0`. -/
theorem one_sub_two_mul_le_areaFactor {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) (b : ℝ) :
    1 - 2 * h ≤ areaFactor h b := by
  unfold areaFactor
  have hc1 : 0 ≤ 1 - Real.cos b ^ 2 := by linarith [Real.cos_sq_le_one b]
  have hk : 0 ≤ (1 - 2 * h) * (h * (1 - Real.cos b ^ 2)) :=
    mul_nonneg (by linarith) (mul_nonneg h0 hc1)
  calc 1 - 2 * h = √((1 - 2 * h) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ √((1 - 2 * h) * (1 - 2 * h * Real.cos b ^ 2)) :=
      Real.sqrt_le_sqrt (by nlinarith [hk])

/-- For `h ≥ 0`, `L_h ≥ 1 - 2h`, because `h cos² b ≤ h`. -/
theorem one_sub_two_mul_le_linearFactor {h : ℝ} (h0 : 0 ≤ h) (b : ℝ) :
    1 - 2 * h ≤ linearFactor h b := by
  unfold linearFactor
  have := mul_le_of_le_one_right h0 (Real.cos_sq_le_one b)
  linarith

/-- The page's bound on the slider range `0 ≤ h ≤ 2/5`, for every tilt `b`:
`0 ≤ L_h - J_h ≤ (5/2) h²`. Both factors are at least `1 - 2h ≥ 1/5`, so `L_h + J_h ≥ 2/5`;
dividing `L_h² - J_h² = h² sin⁴ b ∈ [0, h²]` by `L_h + J_h` gives the two bounds. -/
theorem linearFactor_sub_areaFactor_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 2 / 5) (b : ℝ) :
    0 ≤ linearFactor h b - areaFactor h b ∧
      linearFactor h b - areaFactor h b ≤ 5 / 2 * h ^ 2 := by
  have hJ := one_sub_two_mul_le_areaFactor h0 (by linarith) b
  have hL := one_sub_two_mul_le_linearFactor h0 b
  have hsq := linearFactor_sq_sub_areaFactor_sq (h := h) (by linarith) b
  have s4 : Real.sin b ^ 4 ≤ 1 := by
    calc Real.sin b ^ 4 = (Real.sin b ^ 2) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one b)
  have hprod : (linearFactor h b - areaFactor h b) * (linearFactor h b + areaFactor h b) =
      h ^ 2 * Real.sin b ^ 4 := by
    rw [← hsq]; ring
  have hpos : 2 / 5 ≤ linearFactor h b + areaFactor h b := by linarith
  have hrhs : 0 ≤ h ^ 2 * Real.sin b ^ 4 := by positivity
  have hLJ : 0 ≤ linearFactor h b - areaFactor h b := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg)
      (show 0 < linearFactor h b + areaFactor h b by linarith)
    linarith
  refine ⟨hLJ, ?_⟩
  have e1 := mul_le_mul_of_nonneg_left hpos hLJ
  have e2 : h ^ 2 * Real.sin b ^ 4 ≤ h ^ 2 := mul_le_of_le_one_right (sq_nonneg h) s4
  linarith

/-- The same bound in the Taylor form of the page's `#proof`, with `Φ = -(1 + cos² b)` and the
constant `C = 5/2`: `|J_h - 1 - hΦ| ≤ (5/2) h²` for `0 ≤ h ≤ 2/5` and every tilt `b`. -/
theorem abs_areaFactor_sub_linear_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 2 / 5) (b : ℝ) :
    |areaFactor h b - 1 - h * (-(1 + Real.cos b ^ 2))| ≤ 5 / 2 * h ^ 2 := by
  have hb := linearFactor_sub_areaFactor_bounds h0 h1 b
  have e : areaFactor h b - 1 - h * (-(1 + Real.cos b ^ 2)) =
      -(linearFactor h b - areaFactor h b) := by
    unfold linearFactor; ring
  rw [e, abs_neg, abs_of_nonneg hb.1]
  exact hb.2

/-- The rate of the area factor at `h = 0` is `Φ = -(1 + cos² b)`, which by a hand
computation (not stated in Lean) is `½ tr_P ġ` for `ġ = diag(-2, -2, 0)` on the orthonormal
basis `e₁, cos b e₂ + sin b e₃` of `P`. The radicand is
`1` at `h = 0`, so the square root is differentiable there. -/
theorem hasDerivAt_areaFactor (b : ℝ) :
    HasDerivAt (fun h => areaFactor h b) (-(1 + Real.cos b ^ 2)) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => 1 - 2 * h) (-2) 0 := by
    have := HasDerivAt.const_sub (1 : ℝ) (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' (0 : ℝ)))
    rwa [mul_one] at this
  have h2 : HasDerivAt (fun h : ℝ => 1 - 2 * h * Real.cos b ^ 2) (-(2 * Real.cos b ^ 2)) 0 := by
    have := HasDerivAt.const_sub (1 : ℝ) (HasDerivAt.mul_const
      (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' (0 : ℝ))) (Real.cos b ^ 2))
    rwa [mul_one] at this
  have hs := HasDerivAt.sqrt (HasDerivAt.mul h1 h2) (by norm_num)
  change HasDerivAt (fun h => √((1 - 2 * h) * (1 - 2 * h * Real.cos b ^ 2))) _ 0
  convert hs using 1
  norm_num
  ring

/-- At tilt `b = 0` the plane is tangent to the sphere and `J_h = 1 - 2h` exactly, for
`h ≤ 1/2` (where `1 - 2h ≥ 0`, so `√((1 - 2h)²) = 1 - 2h`). -/
theorem areaFactor_zero_tilt {h : ℝ} (hh : h ≤ 1 / 2) : areaFactor h 0 = 1 - 2 * h := by
  unfold areaFactor
  rw [Real.cos_zero, show (1 - 2 * h) * (1 - 2 * h * 1 ^ 2) = (1 - 2 * h) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

/-- At tilt `b = π/2` the plane contains the circle direction and `J_h = √(1 - 2h)`, for every
real `h`. -/
theorem areaFactor_right_tilt (h : ℝ) : areaFactor h (Real.pi / 2) = √(1 - 2 * h) := by
  unfold areaFactor
  rw [Real.cos_pi_div_two]
  norm_num

/-- The rate at `h = 0` for the tilt `b = 0` is `-2` (`hasDerivAt_areaFactor` with
`cos 0 = 1`). -/
theorem hasDerivAt_areaFactor_zero_tilt : HasDerivAt (fun h => areaFactor h 0) (-2) 0 := by
  convert hasDerivAt_areaFactor 0 using 1
  rw [Real.cos_zero]
  norm_num

/-- The rate at `h = 0` for the tilt `b = π/2` is `-1` (`hasDerivAt_areaFactor` with
`cos (π/2) = 0`). Compared with `hasDerivAt_areaFactor_zero_tilt`, two planes through the same
point change area at different rates. -/
theorem hasDerivAt_areaFactor_right_tilt :
    HasDerivAt (fun h => areaFactor h (Real.pi / 2)) (-1) 0 := by
  convert hasDerivAt_areaFactor (Real.pi / 2) using 1
  rw [Real.cos_pi_div_two]
  norm_num

/-- The readout of the figure `#fixed-plane` at step `h = 1/4` and tilt `b = π/4`
(`cos² b = 1/2`): exact factor `J = √(3/8) ≈ 0.6124`, linear factor `L = 5/8 = 0.625`, and
error `0.01262 < L - J < 0.01263`, from `0.61237 < √(3/8) < 0.61238`. -/
theorem widget_values :
    areaFactor (1 / 4) (Real.pi / 4) = √(3 / 8) ∧ linearFactor (1 / 4) (Real.pi / 4) = 5 / 8 ∧
      1262 / 100000 < linearFactor (1 / 4) (Real.pi / 4) - areaFactor (1 / 4) (Real.pi / 4) ∧
      linearFactor (1 / 4) (Real.pi / 4) - areaFactor (1 / 4) (Real.pi / 4) < 1263 / 100000 := by
  have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hJ : areaFactor (1 / 4) (Real.pi / 4) = √(3 / 8) := by
    unfold areaFactor; rw [hc]; norm_num
  have hL : linearFactor (1 / 4) (Real.pi / 4) = 5 / 8 := by
    unfold linearFactor; rw [hc]; norm_num
  have hlo : (61237 / 100000 : ℝ) < √(3 / 8) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : √(3 / 8) < (61238 / 100000 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨hJ, hL, ?_, ?_⟩ <;> rw [hJ, hL] <;> linarith

/-- The Gram step: for square matrices `B` (the derivative columns in the chosen basis) and `G`
(the Gram matrix of the metric), `det(Bᵀ G B) = (det B)² det G`. -/
theorem det_transpose_mul_mul {n : Type*} [Fintype n] [DecidableEq n] (B G : Matrix n n ℝ) :
    (Bᵀ * G * B).det = B.det ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The page's identity `√det(Bᵀ G_h B) = |det B| √det G_h`, for all square real `B` and `G`.
No sign hypothesis on `det G` is needed, since `(det B)² ≥ 0` and `Real.sqrt_mul` only needs the
first factor nonnegative. -/
theorem sqrt_det_transpose_mul_mul {n : Type*} [Fintype n] [DecidableEq n]
    (B G : Matrix n n ℝ) : √(Bᵀ * G * B).det = |B.det| * √G.det := by
  rw [det_transpose_mul_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Basis independence: if `Oᵀ O = 1` then `det(Oᵀ G O) = det G`, since `(det O)² = 1`. The page
reads this as independence of `J_h = √det G_h` from the orthonormal basis of the plane. -/
theorem det_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n] {O : Matrix n n ℝ}
    (hO : Oᵀ * O = 1) (G : Matrix n n ℝ) : (Oᵀ * G * O).det = G.det := by
  have h1 : O.det ^ 2 = 1 := by
    have := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [sq]
    exact this
  rw [det_transpose_mul_mul, h1, one_mul]

/-- The two spanning vectors of the tilted plane stay `g(h)`-orthogonal, with squared lengths
`1 - 2h` and `(1 - 2h) cos² b + sin² b = 1 - 2h cos² b`. -/
theorem tiltFrame_gram (h b : ℝ) :
    (tiltFrame b)ᵀ * shrinkingMetric h * tiltFrame b =
      Matrix.diagonal ![1 - 2 * h, 1 - 2 * h * Real.cos b ^ 2] := by
  unfold tiltFrame shrinkingMetric
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]
  linear_combination Real.sin_sq_add_cos_sq b

/-- `J_h` is the square root of the Gram determinant of the tilted frame under `g(h)`, as in the
page's `J_h(x, P) = √det[g(τ + h)(eᵢ, eⱼ)]`. -/
theorem areaFactor_eq_sqrt_det_gram (h b : ℝ) :
    areaFactor h b = √((tiltFrame b)ᵀ * shrinkingMetric h * tiltFrame b).det := by
  rw [tiltFrame_gram, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [areaFactor]

end RicciFlow.MeasureTheory.TiltedPlaneAreaFactor
