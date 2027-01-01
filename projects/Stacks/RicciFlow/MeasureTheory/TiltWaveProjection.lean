/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tilt, height and the trace of a projection difference

This file checks the explicit steps of the lesson "Controlling tilt by height"
(`geometric-measure-theory/tilt-bound.html`, Chapter 12, §5). The tilt estimate itself,
`T(0, 3/4, P) ≤ C (E + h)` for an integral varifold, is **not proved here**; only the
elementary calculations that the page uses are.

* **Short waves** (section `#energy`, fold-out `#example`). For a positive integer `k` the graph of
  `f_k(x) = sin(2πkx)/(2πk)` has height at most `1/(2πk)` (`abs_wave_le`), slope
  `f_k' = cos(2πkx)` (`deriv_wave`) with mean square `∫₀¹ (f_k')² = 1/2`
  (`integral_deriv_wave_sq`). Its curvature `|f''|/(1 + f'²)^{3/2}` equals
  `2πk |sin(2πkx)| / (1 + cos²(2πkx))^{3/2}` (`graphCurvature_wave`), is at most `2πk`
  (`graphCurvature_wave_le`) with equality at the crest `x = 1/(4k)`
  (`graphCurvature_wave_crest`), and is at least `πk/2^{3/2}` where `|sin(2πkx)| ≥ 1/2`
  (`le_graphCurvature_wave`). So small height does not control the slope, while the
  maximum curvature grows linearly with `k` (the curvature vanishes at `x = 0` for every
  `k ≥ 1`; the lower bound holds on the stated part of each period); the resulting growth of
  its `L^p` norm in `k` (the set where `|sin| ≥ 1/2` has two thirds of each period) is
  **not proved here**.
* **Projection identities** (fold-out `#trace`). For symmetric idempotent real matrices
  `A = P_S` and `B = P_{P₀}`, the squared Frobenius norm of `A - B` is
  `tr A + tr B - 2 tr(AB)` (`frobenius_sub_sq`); for equal ranks `m` it is
  `2(m - tr(AB)) = 2 tr(A(1 - B))` (`frobenius_sub_sq_eq_two_mul_trace`). Conversely, for
  symmetric idempotents `|A - B|_F² = 2 tr(A(1 - B))` holds exactly when `tr A = tr B`, so the
  equal-rank hypothesis is needed for the plane comparison. For
  `A = Σ eᵢ eᵢᵀ`, `tr(A Q) = Σ |Q eᵢ|²` with `Q = 1 - B` (`trace_frame_mul_eq_sum`); this
  is `b²`, so `|P_S - P_{P₀}|² = 2 b²`. If the `eᵢ` are orthonormal and `B z = 0`
  then `|A z|² ≤ b² |z|²` (`frame_mulVec_dotProduct_le`). For a line at angle `θ` to the
  first axis, `b² = sin² θ` and `b = |sin θ|` (`line_tilt`).
* **Absorption** (section `#absorb`). From `I² ≤ C I E + C h E` with `C ≥ 0`,
  `I² ≤ I²/2 + C'(E² + h²)` with `C' = (C² + C)/2` (`absorb_half`), and for `E, h ≥ 0`,
  `I ≤ √(C² + C) (E + h)` (`absorb`).
* **Smoothing the norm** (fold-out `#smooth`). For `s > 0`, `t ≥ 0`, `0 ≤ η ≤ 1`, the function
  `f_s = η(√(t² + s²) - s)` satisfies `0 ≤ f_s ≤ η t` and `η t - f_s ≤ s`
  (`smoothed_norm_bounds`), and `t ↦ √(t² + s²)` has derivative `t/√(t² + s²)` of
  absolute value at most one (`hasDerivAt_sqrt_sq_add_sq`). Here `t` stands for `|z|`;
  the vector form `|∂_e √(|z|² + s²)| ≤ |Qe| = b` of the page is **not proved here**.
-/

namespace RicciFlow.MeasureTheory.TiltWaveProjection

open Real Matrix

/-- The short wave `f_k(x) = sin(2πkx)/(2πk)` of section `#energy`. -/
noncomputable def wave (k : ℕ) (x : ℝ) : ℝ := Real.sin (2 * π * k * x) / (2 * π * k)

/-- The expression `|f''(x)| / (1 + f'(x)²)^{3/2}` for `f : ℝ → ℝ` at `x` (fold-out
`#example`), written with Mathlib's `deriv`. For a twice continuously differentiable graph
this expression gives its curvature magnitude. Lean assigns zero to each call of `deriv`
where its input is not differentiable. The quotient need not vanish when the original function
fails to be differentiable: for `f(0) = 1` and `f(x) = x²` otherwise, `deriv f` is `x ↦ 2x`
everywhere, so the expression is `2` at `0`. -/
noncomputable def graphCurvature (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  |deriv (deriv f) x| / (1 + deriv f x ^ 2) ^ (3 / 2 : ℝ)

/-- The frequency factor `2πk` is positive for `k ≥ 1`. -/
theorem wave_const_pos (k : ℕ) (hk : 1 ≤ k) : 0 < 2 * π * (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_pos (mul_pos two_pos Real.pi_pos) (by linarith)

/-- The squared Frobenius norm `Σᵢⱼ Mᵢⱼ²` is `tr(Mᵀ M)`. -/
theorem sum_sq_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, M i j ^ 2) = (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- The height of the wave is at most `1/(2πk)`, which tends to zero. -/
theorem abs_wave_le (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : |wave k x| ≤ 1 / (2 * π * k) := by
  have hc : 0 < 2 * π * (k : ℝ) := wave_const_pos k hk
  rw [wave, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) hc.le

/-- Differentiation cancels the factor `1/(2πk)`: the slope is `cos(2πkx)`. The hypothesis
`k ≥ 1` is needed (for `k = 0` the wave is `0` in Lean). -/
theorem deriv_wave (k : ℕ) (hk : 1 ≤ k) :
    deriv (wave k) = fun x => Real.cos (2 * π * k * x) := by
  funext x
  have hc : 2 * π * (k : ℝ) ≠ 0 := (wave_const_pos k hk).ne'
  have h : HasDerivAt (wave k) (Real.cos (2 * π * k * x)) x := by
    have := ((hasDerivAt_id x).const_mul (2 * π * (k : ℝ))).sin.div_const (2 * π * (k : ℝ))
    simp only [id_eq, mul_one] at this
    rw [mul_div_assoc, div_self hc, mul_one] at this
    exact this
  exact h.deriv

/-- The mean square slope over `[0, 1]` is `1/2` for every `k ≥ 1`. -/
theorem integral_deriv_wave_sq (k : ℕ) (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..1, deriv (wave k) x ^ 2) = 1 / 2 := by
  have hc : 2 * π * (k : ℝ) ≠ 0 := (wave_const_pos k hk).ne'
  have hs : Real.sin (2 * π * k) = 0 := by
    rw [← Real.sin_nat_mul_pi (2 * k)]
    congr 1
    push_cast
    ring
  simp only [deriv_wave k hk]
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hc, integral_cos_sq]
  simp only [mul_zero, mul_one, hs, Real.sin_zero, smul_eq_mul]
  field_simp
  ring

/-- The curvature of the wave: `|f''|/(1 + f'²)^{3/2} = 2πk|sin(2πkx)|/(1 + cos²(2πkx))^{3/2}`. -/
theorem graphCurvature_wave (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    graphCurvature (wave k) x =
      2 * π * k * |Real.sin (2 * π * k * x)| /
        (1 + Real.cos (2 * π * k * x) ^ 2) ^ (3 / 2 : ℝ) := by
  have hc : 0 < 2 * π * (k : ℝ) := wave_const_pos k hk
  have h2 : HasDerivAt (fun x => Real.cos (2 * π * k * x))
      (-Real.sin (2 * π * k * x) * (2 * π * k)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * π * (k : ℝ))).cos
  rw [graphCurvature, deriv_wave k hk, h2.deriv]
  congr 1
  rw [abs_mul, abs_neg, abs_of_pos hc, mul_comm]

/-- The curvature of the wave is at most `2πk` (numerator `≤ 2πk`, denominator `≥ 1`). -/
theorem graphCurvature_wave_le (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    graphCurvature (wave k) x ≤ 2 * π * k := by
  have hc : 0 < 2 * π * (k : ℝ) := wave_const_pos k hk
  rw [graphCurvature_wave k hk x]
  have hD : 1 ≤ (1 + Real.cos (2 * π * k * x) ^ 2) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg (Real.cos (2 * π * k * x))]) (by norm_num)
  calc 2 * π * k * |Real.sin (2 * π * k * x)| /
        (1 + Real.cos (2 * π * k * x) ^ 2) ^ (3 / 2 : ℝ)
      ≤ 2 * π * k * |Real.sin (2 * π * k * x)| :=
        div_le_self (mul_nonneg hc.le (abs_nonneg _)) hD
    _ ≤ 2 * π * k := mul_le_of_le_one_right hc.le (abs_sin_le_one _)

/-- At the first crest `x = 1/(4k)` the curvature equals its maximum `2πk`. -/
theorem graphCurvature_wave_crest (k : ℕ) (hk : 1 ≤ k) :
    graphCurvature (wave k) (1 / (4 * k)) = 2 * π * k := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hx : 2 * π * (k : ℝ) * (1 / (4 * k)) = π / 2 := by
    field_simp
    ring
  rw [graphCurvature_wave k hk, hx, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- Where `|sin(2πkx)| ≥ 1/2` the curvature is at least `πk/2^{3/2}`
(the denominator is at most `2^{3/2}`). -/
theorem le_graphCurvature_wave (k : ℕ) (hk : 1 ≤ k) (x : ℝ)
    (hx : 1 / 2 ≤ |Real.sin (2 * π * k * x)|) :
    π * k / 2 ^ (3 / 2 : ℝ) ≤ graphCurvature (wave k) x := by
  have hc : 0 < 2 * π * (k : ℝ) := wave_const_pos k hk
  rw [graphCurvature_wave k hk x]
  have hD : (1 + Real.cos (2 * π * k * x) ^ 2) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (by nlinarith [Real.cos_sq_le_one (2 * π * k * x)]) (by norm_num)
  have hD0 : 0 < (1 + Real.cos (2 * π * k * x) ^ 2) ^ (3 / 2 : ℝ) := by positivity
  exact div_le_div₀ (mul_nonneg hc.le (abs_nonneg _)) (by nlinarith) hD0 hD

/-- For symmetric idempotent `A`, `B` (orthogonal projections), the squared Frobenius
norm of `A - B` is `tr A + tr B - 2 tr(AB)`. No rank condition is needed here. -/
theorem frobenius_sub_sq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A * A = A)
    (hAt : Aᵀ = A) (hB : B * B = B) (hBt : Bᵀ = B) :
    (∑ i, ∑ j, (A - B) i j ^ 2) = A.trace + B.trace - 2 * (A * B).trace := by
  rw [sum_sq_eq_trace, Matrix.transpose_sub, hAt, hBt]
  have h : (A - B) * (A - B) = A - A * B - B * A + B := by
    rw [sub_mul, mul_sub, mul_sub, hA, hB]
    abel
  rw [h, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  ring

/-- Fold-out `#trace`: two orthogonal projections of the same rank `m` (trace `m`) satisfy
`|A - B|² = 2m - 2 tr(AB) = 2 tr(A(1 - B))`. With `A = P_S`, `B = P_{P₀}`, `Q = 1 - B`
this is `|P_S - P_{P₀}|² = 2 tr(P_S Q)`. -/
theorem frobenius_sub_sq_eq_two_mul_trace {n : ℕ} (m : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A * A = A) (hAt : Aᵀ = A) (hB : B * B = B) (hBt : Bᵀ = B)
    (hAm : A.trace = m) (hBm : B.trace = m) :
    (∑ i, ∑ j, (A - B) i j ^ 2) = 2 * (m - (A * B).trace) ∧
      (∑ i, ∑ j, (A - B) i j ^ 2) = 2 * (A * (1 - B)).trace := by
  have h := frobenius_sub_sq A B hA hAt hB hBt
  have h2 : (A * (1 - B)).trace = A.trace - (A * B).trace := by
    rw [mul_sub, mul_one, Matrix.trace_sub]
  refine ⟨by rw [h, hAm, hBm]; ring, by rw [h, h2, hAm, hBm]; ring⟩

/-- Fold-out `#trace`: for `A = Σᵢ eᵢ eᵢᵀ` and `Q = 1 - B` with `B` symmetric idempotent,
`tr(A Q) = Σᵢ |Q eᵢ|² = b²` (each `eᵢ · Q eᵢ = |Q eᵢ|²` because `Q` is a symmetric
idempotent). Orthonormality of the `eᵢ` is not used. -/
theorem trace_frame_mul_eq_sum {m n : ℕ} (e : Fin m → Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B * B = B) (hBt : Bᵀ = B) :
    ((∑ i, vecMulVec (e i) (e i)) * (1 - B)).trace =
      ∑ i, ((1 - B) *ᵥ e i) ⬝ᵥ ((1 - B) *ᵥ e i) := by
  have hQt : (1 - B)ᵀ = 1 - B := by rw [Matrix.transpose_sub, Matrix.transpose_one, hBt]
  have hQ : (1 - B) * (1 - B) = 1 - B := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hB, sub_self, sub_zero]
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, Matrix.mulVec_mulVec, hQ]

/-- Fold-out `#trace`: if `e₁, …, e_m` are orthonormal, `A = Σ eᵢ eᵢᵀ` is the projection
`P_S`, `B` is symmetric and `B z = 0` (so `Q z = z` for `Q = 1 - B`), then
`|P_S z|² = Σᵢ (z · Q eᵢ)² ≤ b² |z|²` with `b² = Σᵢ |Q eᵢ|²` (Cauchy–Schwarz). -/
theorem frame_mulVec_dotProduct_le {m n : ℕ} (e : Fin m → Fin n → ℝ)
    (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (B : Matrix (Fin n) (Fin n) ℝ)
    (hBt : Bᵀ = B) (z : Fin n → ℝ) (hz : B *ᵥ z = 0) :
    ((∑ i, vecMulVec (e i) (e i)) *ᵥ z) ⬝ᵥ ((∑ i, vecMulVec (e i) (e i)) *ᵥ z) ≤
      (∑ i, ((1 - B) *ᵥ e i) ⬝ᵥ ((1 - B) *ᵥ e i)) * (z ⬝ᵥ z) := by
  have hQt : (1 - B)ᵀ = 1 - B := by rw [Matrix.transpose_sub, Matrix.transpose_one, hBt]
  have hQz : (1 - B) *ᵥ z = z := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hz, sub_zero]
  have hAz : (∑ i, vecMulVec (e i) (e i)) *ᵥ z = ∑ i, (e i ⬝ᵥ z) • e i := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have hnorm : (∑ i, (e i ⬝ᵥ z) • e i) ⬝ᵥ (∑ i, (e i ⬝ᵥ z) • e i) =
      ∑ i, (e i ⬝ᵥ z) ^ 2 := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, he,
      smul_eq_mul]
    simp [mul_ite, sq]
  have hc : ∀ i, e i ⬝ᵥ z = ((1 - B) *ᵥ e i) ⬝ᵥ z := by
    intro i
    conv_lhs => rw [← hQz]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt]
  have hcs : ∀ u : Fin n → ℝ, (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
    intro u
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z
  rw [hAz, hnorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc i]
  exact hcs _

/-- The line case of fold-out `#trace`: for the unit vector `e = (cos θ, sin θ)` and the
projection `B` onto the first axis, `b² = |(1 - B) e|² = sin² θ`,
`|e eᵀ - B|² = 2 sin² θ`, and `b = |sin θ|`. -/
theorem line_tilt (θ : ℝ) :
    ((1 - !![(1 : ℝ), 0; 0, 0]) *ᵥ ![Real.cos θ, Real.sin θ]) ⬝ᵥ
        ((1 - !![(1 : ℝ), 0; 0, 0]) *ᵥ ![Real.cos θ, Real.sin θ]) = Real.sin θ ^ 2 ∧
      (∑ i, ∑ j, (vecMulVec ![Real.cos θ, Real.sin θ] ![Real.cos θ, Real.sin θ] -
          !![(1 : ℝ), 0; 0, 0]) i j ^ 2) = 2 * Real.sin θ ^ 2 ∧
      Real.sqrt (Real.sin θ ^ 2) = |Real.sin θ| := by
  refine ⟨?_, ?_, Real.sqrt_sq_eq_abs _⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, sq]
  · simp [Fin.sum_univ_two]
    linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) * Real.sin_sq_add_cos_sq θ

/-- Section `#absorb`: if `I² ≤ C I E + C h E` with `C ≥ 0`, then
`I² ≤ I²/2 + C'(E² + h²)` with `C' = (C² + C)/2`. This uses `2uv ≤ u² + v²` with
`u = I`, `v = C E` (any sign), then with `h`, `E` (where `C ≥ 0` is used). -/
theorem absorb_half (I E h C : ℝ) (hC : 0 ≤ C) (hI2 : I ^ 2 ≤ C * I * E + C * h * E) :
    I ^ 2 ≤ I ^ 2 / 2 + (C ^ 2 + C) / 2 * (E ^ 2 + h ^ 2) := by
  nlinarith [sq_nonneg (I - C * E), mul_nonneg hC (sq_nonneg (h - E)), sq_nonneg (C * h)]

/-- Section `#absorb`: under the hypotheses of `absorb_half` and `E, h ≥ 0`,
`I ≤ √(C² + C) (E + h)` (subtract `I²/2`, use `E² + h² ≤ (E + h)²`, take square roots). -/
theorem absorb (I E h C : ℝ) (hE : 0 ≤ E) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hI2 : I ^ 2 ≤ C * I * E + C * h * E) :
    I ≤ Real.sqrt (C ^ 2 + C) * (E + h) := by
  have h1 := absorb_half I E h C hC hI2
  have hC' : 0 ≤ C ^ 2 + C := add_nonneg (sq_nonneg C) hC
  have hEh : 0 ≤ E + h := add_nonneg hE hh
  have h2 : I ^ 2 ≤ (C ^ 2 + C) * (E + h) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hC' hE) hh]
  calc I ≤ |I| := le_abs_self I
    _ = Real.sqrt (I ^ 2) := (Real.sqrt_sq_eq_abs I).symm
    _ ≤ Real.sqrt ((C ^ 2 + C) * (E + h) ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (C ^ 2 + C) * (E + h) := by rw [Real.sqrt_mul hC', Real.sqrt_sq hEh]

/-- Fold-out `#smooth`, with `t = |z| ≥ 0` and a cutoff value `0 ≤ η ≤ 1`: the smoothed norm
`f_s = η(√(t² + s²) - s)` satisfies `0 ≤ f_s ≤ η t` and `0 ≤ η t - f_s ≤ s`
(the lower bound `0 ≤ η t - f_s` is the second conjunct). -/
theorem smoothed_norm_bounds (s t η : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    0 ≤ η * (Real.sqrt (t ^ 2 + s ^ 2) - s) ∧ η * (Real.sqrt (t ^ 2 + s ^ 2) - s) ≤ η * t ∧
      η * t - η * (Real.sqrt (t ^ 2 + s ^ 2) - s) ≤ s := by
  have hr1 : s ≤ Real.sqrt (t ^ 2 + s ^ 2) := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have hr2 : t ≤ Real.sqrt (t ^ 2 + s ^ 2) := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have hr3 : Real.sqrt (t ^ 2 + s ^ 2) ≤ t + s := by
    calc _ ≤ Real.sqrt ((t + s) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = t + s := Real.sqrt_sq (by linarith)
  refine ⟨mul_nonneg hη0 (by linarith), ?_, ?_⟩
  · nlinarith [mul_nonneg hη0 (by linarith : (0 : ℝ) ≤ t + s - Real.sqrt (t ^ 2 + s ^ 2))]
  · nlinarith [mul_nonneg hη0 (by linarith : (0 : ℝ) ≤ Real.sqrt (t ^ 2 + s ^ 2) - t),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) hs.le]

/-- Fold-out `#smooth`, scalar form: for `s > 0`, `u ↦ √(u² + s²)` is differentiable with
derivative `t/√(t² + s²)` at `t`, and this derivative has absolute value at most one. -/
theorem hasDerivAt_sqrt_sq_add_sq (s t : ℝ) (hs : 0 < s) :
    HasDerivAt (fun u => Real.sqrt (u ^ 2 + s ^ 2)) (t / Real.sqrt (t ^ 2 + s ^ 2)) t ∧
      |t / Real.sqrt (t ^ 2 + s ^ 2)| ≤ 1 := by
  have hpos : 0 < t ^ 2 + s ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hs 2)
  have hsq : 0 < Real.sqrt (t ^ 2 + s ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun u => u ^ 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (s ^ 2)
    convert h1.sqrt hpos.ne' using 1
    field_simp
  · rw [abs_div, abs_of_pos hsq, div_le_one hsq]
    calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)

end RicciFlow.MeasureTheory.TiltWaveProjection
