/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Closing a matrix estimate with the relative speed

Source: the page "A matrix estimate using relative speed",
<https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/matrix.html>.

On that page, on the sphere of area `8π`, a solution of the normalized flow is compared with
its potential `f`. At one point and one time the page works with vectors in a real inner product
space `E` (the tangent plane):

* `p = ∇L`, where `L = log ρ` and `ρ = e^{-t} + (1 - e^{-t})R`, with energy `Z = |p|²`;
* `v = ∇f`, the gradient of the potential;
* the relative speed `d = p - v` and its energy `J = |d|²`;
* a shear endomorphism `M` with operator norm `‖M‖ ≤ H`;
* the shift `k = (e^t - 1)⁻¹`, which is at most `1` once `t ≥ log 2`;
* `W = Hess w` with `Y = |Hess w|²`, the matrix `B = W + I/2 + M`;
* the test endomorphism `P = B / k - (J + A u) I`.

This file proves several of the algebraic and one-variable steps that close the estimate.
It does not assemble the reaction bound for `P` or the bound `-C₂ e^t`:

* `relative_speed_bound`: `2⟨d, kp + 2Mp⟩ ≤ |d|² + (1 + 2H)²|p|²`. Here `k ≤ 1` and
  `‖M‖ ≤ H` give `‖kp + 2Mp‖ ≤ (1 + 2H)|p|`, and Young's inequality does the rest.
* `relative_energy_le`: `J ≤ 2Z + 2|v|²`.
* `relative_speed_closing`: if `D J = J + 2⟨d, (kI + 2M)p⟩ - 2Y`, then
  `D J ≤ (4 + (1 + 2H)²) Z + 4|v|² - 2Y`.
* `square_completion`: `-k/2 ≤ 2m²/k + 2m` for `k > 0`.
* `late_shift` and `shift_deriv`: the size of `k` for `t ≥ log 2`, and `k' = -k(1 + k)`.
* `eigen_gap_le` and `gap_term_lower`: the gap between two diagonal entries of `B` is at
  most `2(√Y + H)`, and the gap term in the reaction formula is at least `-1/2 - 2H`.
* `matrix_bound_of_test`: a lower bound for the test endomorphism `P` gives a lower
  bound for `B`.
* `comparison_slope`: the barrier `λ₀ - ε - (C₂ + ε)(e^s - e^{t₀})` falls strictly faster
  than `-C₂ e^t`.

The PDE inputs are **not** proved here. These are the evolution identity
`D J = J + 2⟨d, (kI + 2M)p⟩ - 2Y`, the reaction formula for the smallest eigenvalue of `P`,
and the first-contact argument. Each theorem takes the needed identity or bound as a
hypothesis. Geometric bounds also enter as hypotheses: `‖M‖ ≤ H` (shear damping and the lower
curvature barrier), `R ≥ -k` (giving `r = R/k ≥ -1`), `u ≥ -log(1 + d₀)`, and the bound
`⟨We₁,e₁⟩² + ⟨We₂,e₂⟩² ≤ Y`, which follows from `Y = |Hess w|²` in an orthonormal frame.

The site checks two scalar steps in Lean, in `RicciFlow.SurfaceObservers` on its page
"Lean proofs of nine scalar calculations": `relative_speed`, the cancellation identity for
`D J`, and `gap_absorption`. `gap_term_lower` is an operator form of `gap_absorption`. The
identity `relative_speed` is not reproved here; it enters `relative_speed_closing` as the
hypothesis `hDJ`. The page presents this as a project argument for examination; no
independent mathematical review is implied.
-/

namespace RicciFlow.Geometry.RicciFlowExamples.MatrixEstimateClosing

open Real

/-- **Relative energy bound.** The energy `J = |p - v|²` of the relative speed is at most
`2Z + 2|v|²`, where `Z = |p|²`. This is the parallelogram inequality. -/
theorem relative_energy_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p v : E) : ‖p - v‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le p v
  nlinarith [sq_nonneg (‖p‖ - ‖v‖), norm_nonneg (p - v)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The speed vector `kp + 2Mp` in the relative speed identity has length at most
`(1 + 2H)|p|`. The bound `k ≤ 1` controls `k|p|`, and `‖M‖ ≤ H` controls `2|Mp|`. -/
theorem norm_shift_shear_le (M : E →L[ℝ] E) (p : E) (k H : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hM : ‖M‖ ≤ H) : ‖k • p + (2 : ℝ) • M p‖ ≤ (1 + 2 * H) * ‖p‖ := by
  have h1 : ‖k • p‖ ≤ ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk0]
    exact mul_le_of_le_one_left (norm_nonneg _) hk1
  have h2 : ‖(2 : ℝ) • M p‖ ≤ 2 * H * ‖p‖ := by
    rw [norm_smul, Real.norm_two, mul_assoc]
    gcongr
    exact (M.le_opNorm p).trans (by gcongr)
  calc ‖k • p + (2 : ℝ) • M p‖ ≤ ‖k • p‖ + ‖(2 : ℝ) • M p‖ := norm_add_le _ _
    _ ≤ ‖p‖ + 2 * H * ‖p‖ := add_le_add h1 h2
    _ = (1 + 2 * H) * ‖p‖ := by ring

/-- **Relative speed bound.** With `d = p - v` the relative speed, `k ∈ [0, 1]` the shift and
`M` the shear with `‖M‖ ≤ H`, the cross term in the evolution of `J = |d|²` satisfies
`2⟨d, kp + 2Mp⟩ ≤ |d|² + (1 + 2H)²|p|²`. This is Young's inequality `2⟨a, b⟩ ≤ |a|² + |b|²`
with `|kp + 2Mp| ≤ (1 + 2H)|p|` from `k ≤ 1` and `‖M‖ ≤ H`. -/
theorem relative_speed_bound (M : E →L[ℝ] E) (p v : E) (k H : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hM : ‖M‖ ≤ H) :
    2 * inner ℝ (p - v) (k • p + (2 : ℝ) • M p) ≤ ‖p - v‖ ^ 2 + (1 + 2 * H) ^ 2 * ‖p‖ ^ 2 := by
  set q := k • p + (2 : ℝ) • M p
  have hq : ‖q‖ ≤ (1 + 2 * H) * ‖p‖ := norm_shift_shear_le M p k H hk0 hk1 hM
  have hcs : inner ℝ (p - v) q ≤ ‖p - v‖ * ‖q‖ := real_inner_le_norm _ _
  have hq2 : ‖q‖ ^ 2 ≤ ((1 + 2 * H) * ‖p‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖p - v‖ - ‖q‖)]

/-- **Closing the relative speed estimate.** Suppose the parabolic operator applied to
`J = |d|²` is `DJ = J + 2⟨d, kp + 2Mp⟩ - 2Y`, where `Y = |Hess w|²`. This identity is a PDE
input from the page, taken here as the hypothesis `hDJ`. Then
`DJ ≤ (4 + (1 + 2H)²) Z + 4|v|² - 2Y`. The cross term uses `relative_speed_bound`
(which needs `k ∈ [0, 1]` and `‖M‖ ≤ H`), and the two copies of `J` use
`relative_energy_le`. -/
theorem relative_speed_closing (M : E →L[ℝ] E) (p v : E) (k H Y DJ : ℝ) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) (hM : ‖M‖ ≤ H)
    (hDJ : DJ = ‖p - v‖ ^ 2 + 2 * inner ℝ (p - v) (k • p + (2 : ℝ) • M p) - 2 * Y) :
    DJ ≤ (4 + (1 + 2 * H) ^ 2) * ‖p‖ ^ 2 + 4 * ‖v‖ ^ 2 - 2 * Y := by
  have h1 := relative_speed_bound M p v k H hk0 hk1 hM
  have h2 := relative_energy_le p v
  rw [hDJ]
  nlinarith

/-- **Completing the square.** For a shift `k > 0` and a real `m`,
`2m²/k + 2m ≥ -k/2`, since `2m²/k + 2m + k/2 = (2/k)(m + k/2)²`. -/
theorem square_completion (k m : ℝ) (hk : 0 < k) : -(k / 2) ≤ 2 * m ^ 2 / k + 2 * m := by
  have h : 2 * m ^ 2 / k + 2 * m + k / 2 = 2 * (m + k / 2) ^ 2 / k := by
    field_simp
    ring
  have h' : 0 ≤ 2 * (m + k / 2) ^ 2 / k := by positivity
  linarith

/-- **The shift at late times.** For `t ≥ log 2` the shift `k = (e^t - 1)⁻¹` satisfies
`0 < k ≤ 1` and `k e^t ≤ 2`. All three follow from `e^t ≥ 2`. -/
theorem late_shift (t : ℝ) (ht : Real.log 2 ≤ t) :
    0 < (Real.exp t - 1)⁻¹ ∧ (Real.exp t - 1)⁻¹ ≤ 1 ∧ (Real.exp t - 1)⁻¹ * Real.exp t ≤ 2 := by
  have h2 : 2 ≤ Real.exp t := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have hpos : 0 < Real.exp t - 1 := by linarith
  refine ⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ (by linarith), ?_⟩
  rw [inv_mul_le_iff₀ hpos]
  linarith

/-- **The derivative of the shift.** For `t > 0` the shift `k(s) = (e^s - 1)⁻¹` has
derivative `k' = -k(1 + k)` at `t`. Indeed `k' = -e^t/(e^t - 1)²` and
`1 + k = e^t/(e^t - 1)`. The hypothesis `t > 0` makes `e^t - 1 ≠ 0`. -/
theorem shift_deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => (Real.exp s - 1)⁻¹)
      (-((Real.exp t - 1)⁻¹ * (1 + (Real.exp t - 1)⁻¹))) t := by
  have hne : Real.exp t - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.mpr ht
    linarith
  have h0 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const 1
  have h := h0.inv hne
  convert h using 1
  field_simp
  ring

/-- The diagonal entry `⟨(W + I/2 + M)e, e⟩` of `B` at a unit vector `e` equals
`⟨We, e⟩ + 1/2 + ⟨Me, e⟩`. -/
theorem inner_B_unit (W M : E →L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e) e
      = inner ℝ (W e) e + 1 / 2 + inner ℝ (M e) e := by
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he]
  ring

/-- The shear entry `⟨Me, e⟩` at a unit vector `e` is at most `‖M‖` in absolute value. -/
theorem abs_inner_unit_le (M : E →L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    |inner ℝ (M e) e| ≤ ‖M‖ := by
  calc |inner ℝ (M e) e| ≤ ‖M e‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖M‖ * ‖e‖ * ‖e‖ := by gcongr; exact M.le_opNorm e
    _ = ‖M‖ := by rw [he]; ring

/-- **The eigenvalue gap of `B`.** Let `B = W + I/2 + M`, with `W = Hess w` and the shear
`M`. For unit vectors `e₁, e₂` with `⟨We₁, e₁⟩² + ⟨We₂, e₂⟩² ≤ Y`, the gap
`⟨Be₂, e₂⟩ - ⟨Be₁, e₁⟩` is at most `2(√Y + H)`. The `I/2` terms cancel because `e₁, e₂` are
unit vectors. `‖M‖ ≤ H` bounds each shear entry by `H`. Finally
`w₂₂ - w₁₁ ≤ √2 √(w₁₁² + w₂₂²) ≤ 2√Y`. Here `e₁`, `e₂` need not be eigenvectors or
orthogonal. On the page they form the orthonormal eigenbasis of `B`, and then `hW` follows
from `Y = |Hess w|²`. -/
theorem eigen_gap_le (W M : E →L[ℝ] E) (e₁ e₂ : E) (Y H : ℝ) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (hY : 0 ≤ Y) (hW : inner ℝ (W e₁) e₁ ^ 2 + inner ℝ (W e₂) e₂ ^ 2 ≤ Y)
    (hM : ‖M‖ ≤ H) :
    inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₂) e₂
      - inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₁) e₁
      ≤ 2 * (Real.sqrt Y + H) := by
  rw [inner_B_unit W M e₁ he₁, inner_B_unit W M e₂ he₂]
  have hm₁ := abs_le.mp ((abs_inner_unit_le M e₁ he₁).trans hM)
  have hm₂ := abs_le.mp ((abs_inner_unit_le M e₂ he₂).trans hM)
  set a := inner ℝ (W e₁) e₁
  set b := inner ℝ (W e₂) e₂
  have hs := Real.sq_sqrt hY
  have hs0 := Real.sqrt_nonneg Y
  have hgap : b - a ≤ 2 * Real.sqrt Y := by
    nlinarith [sq_nonneg (a + b)]
  linarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2]

/-- **The gap term in the reaction formula.** Let `B = W + I/2 + M` as in `eigen_gap_le`, with
`⟨Be₁, e₁⟩ ≤ ⟨Be₂, e₂⟩`, and let `r ≥ -1`. Then
`r(⟨Be₂, e₂⟩ - ⟨Be₁, e₁⟩) + 2Y ≥ -1/2 - 2H`. The gap `g` is nonnegative by the ordering, and
`g ≤ 2(√Y + H)` by `eigen_gap_le`. So `rg ≥ -g ≥ -2√Y - 2H`, and
`2Y - 2√Y + 1/2 = 2(√Y - 1/2)² ≥ 0` absorbs the rest. -/
theorem gap_term_lower (W M : E →L[ℝ] E) (e₁ e₂ : E) (Y H r : ℝ) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (hY : 0 ≤ Y) (hW : inner ℝ (W e₁) e₁ ^ 2 + inner ℝ (W e₂) e₂ ^ 2 ≤ Y)
    (hM : ‖M‖ ≤ H) (hr : -1 ≤ r)
    (horder : inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₁) e₁
      ≤ inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₂) e₂) :
    -(1 / 2) - 2 * H ≤ r * (inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₂) e₂
      - inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₁) e₁) + 2 * Y := by
  have hgap := eigen_gap_le W M e₁ e₂ Y H he₁ he₂ hY hW hM
  set g := inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₂) e₂
      - inner ℝ ((W + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + M) e₁) e₁ with hg
  have hg0 : 0 ≤ g := by rw [hg]; linarith
  have hs := Real.sq_sqrt hY
  have hrg : -g ≤ r * g := by nlinarith
  nlinarith [sq_nonneg (Real.sqrt Y - 1 / 2)]

/-- **From the test endomorphism to `B`.** Write `B = k(P + (J + Au)I)`, that is,
`P = B/k - (J + Au)I` is the test endomorphism. Suppose the first-contact argument (a PDE
input, the hypothesis `hP`) gives `⟨Px, x⟩ ≥ -C₃ e^t |x|²`. Then
`⟨Bx, x⟩ ≥ (kJ - (A log(1 + d₀) + 2C₃))|x|²`. The hypotheses enter as follows:
`k e^t ≤ 2` and `C₃ ≥ 0` bound `k C₃ e^t ≤ 2C₃`; `u ≥ -log(1 + d₀)` with `k A ≥ 0` gives
`kAu ≥ -kA log(1 + d₀)`; and `k ≤ 1` with `A log(1 + d₀) ≥ 0` (from `d₀ ≥ 0`) gives
`-kA log(1 + d₀) ≥ -A log(1 + d₀)`. -/
theorem matrix_bound_of_test (B P : E →L[ℝ] E) (k t J A u d₀ C₃ : ℝ) (hk0 : 0 < k)
    (hk1 : k ≤ 1) (hke : k * Real.exp t ≤ 2) (hA : 0 ≤ A) (hd₀ : 0 ≤ d₀) (hC₃ : 0 ≤ C₃)
    (hu : -Real.log (1 + d₀) ≤ u)
    (hB : B = k • (P + (J + A * u) • ContinuousLinearMap.id ℝ E))
    (hP : ∀ x, -(C₃ * Real.exp t) * ‖x‖ ^ 2 ≤ inner ℝ (P x) x) :
    ∀ x, (k * J - (A * Real.log (1 + d₀) + 2 * C₃)) * ‖x‖ ^ 2 ≤ inner ℝ (B x) x := by
  intro x
  have hBx : inner ℝ (B x) x = k * inner ℝ (P x) x + k * (J + A * u) * ‖x‖ ^ 2 := by
    rw [hB]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq]
    ring
  rw [hBx]
  set L := Real.log (1 + d₀)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hx := sq_nonneg ‖x‖
  have h1 : -(2 * C₃) * ‖x‖ ^ 2 ≤ k * inner ℝ (P x) x := by
    have := mul_le_mul_of_nonneg_left (hP x) hk0.le
    have h' : k * (C₃ * Real.exp t) ≤ 2 * C₃ := by nlinarith
    nlinarith
  have h2 : -(A * L) ≤ k * (A * u) := by
    have hAu : -(A * L) ≤ A * u := by nlinarith
    have hAL : 0 ≤ A * L := mul_nonneg hA hL
    nlinarith
  nlinarith

/-- **The comparison barrier falls faster than the bound.** For `ε > 0`, the barrier
`s ↦ λ₀ - ε - (C₂ + ε)(e^s - e^{t₀})` has derivative `-(C₂ + ε)e^t` at `t`, and this is
strictly less than `-C₂ e^t`. The strict inequality uses `ε > 0` and `e^t > 0`. -/
theorem comparison_slope (lam₀ ε C₂ t₀ t : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun s => lam₀ - ε - (C₂ + ε) * (Real.exp s - Real.exp t₀))
        (-((C₂ + ε) * Real.exp t)) t ∧
      -((C₂ + ε) * Real.exp t) < -(C₂ * Real.exp t) := by
  refine ⟨?_, ?_⟩
  · have h := (((Real.hasDerivAt_exp t).sub_const (Real.exp t₀)).const_mul (C₂ + ε)).const_sub
      (lam₀ - ε)
    convert h using 1
  · have := Real.exp_pos t
    nlinarith

end RicciFlow.Geometry.RicciFlowExamples.MatrixEstimateClosing
