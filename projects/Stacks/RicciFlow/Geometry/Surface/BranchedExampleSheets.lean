/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The branched minimal disk `(z² - z̄⁴/2, (4/3) Re z³)`

Source: `minimal-submanifolds/meeks-yau/branch.html`, the item `#example` (a section) with its
figures `#heights` and the item `#scale` (Differential Geometry Stacks Project).

Write `f = (P, u) : ℂ → ℂ × ℝ` with horizontal projection `P z = z² - (1/2) z̄⁴` and height
`u z = (4/3) Re z³`. This file checks the explicit calculations of the page:

* `P (-z) = P z` and `u (-z) = -u z`, so `z` and `-z` lie over the same projected point;
* `u (r e^{iθ}) = (4/3) r³ cos 3θ`, and for `r > 0` the two heights agree exactly on the six
  rays `θ = π/6 + kπ/3`;
* the partial derivatives `∂ₓP = 2z - 2z̄³`, `∂_yP = 2iz + 2iz̄³`, `∂ₓu = 4 Re z²`,
  `∂_yu = -4 Im z²` (as real derivatives along `t ↦ z + t` and `t ↦ z + t i`), and the weak
  conformality identities `|f_x|² = |f_y|²`, `⟨f_x, f_y⟩ = 0` at every `z`. At `z = 0` all four
  formulas give `0`, so `0` is the branch point (an evaluation done in
  `checks/BranchedExampleSheetsChecks.lean`, not a theorem of this file);
* after dividing by `r²`, the vertical gap between the two sheets over `|z| ≤ r` is at most
  `8r/3`, with equality at `ξ = 1`.

Harmonicity of the components, the local injectivity of `P` away from `0`, and the
intersection-arc and area arguments of the page are not proved here.
-/

namespace RicciFlow.Geometry.Surface.BranchedExampleSheets

open Complex

/-- The horizontal projection `P z = z² - (1/2) z̄⁴` of the example. -/
noncomputable def P (z : ℂ) : ℂ := z ^ 2 - (1 / 2) * (starRingEnd ℂ z) ^ 4

/-- The height `u z = (4/3) Re (z³)` of the example. -/
noncomputable def u (z : ℂ) : ℝ := 4 / 3 * (z ^ 3).re

/-- The `x`-partial derivative `2z - 2 z̄³` of `P` (proved in `hasDerivAt_P_x`). -/
noncomputable def Px (z : ℂ) : ℂ := 2 * z - 2 * (starRingEnd ℂ z) ^ 3

/-- The `y`-partial derivative `2iz + 2i z̄³` of `P` (proved in `hasDerivAt_P_y`). -/
noncomputable def Py (z : ℂ) : ℂ := 2 * I * z + 2 * I * (starRingEnd ℂ z) ^ 3

/-- The `x`-partial derivative `4 Re (z²)` of `u` (proved in `hasDerivAt_u_x`). -/
noncomputable def ux (z : ℂ) : ℝ := 4 * (z ^ 2).re

/-- The `y`-partial derivative `-4 Im (z²)` of `u` (proved in `hasDerivAt_u_y`). -/
noncomputable def uy (z : ℂ) : ℝ := -4 * (z ^ 2).im

/-- **Symmetry of the projection.** The parameters `z` and `-z` have the same horizontal
projection: `P (-z) = P z`, since both terms of `P` have even degree. -/
theorem P_neg : ∀ z : ℂ, P (-z) = P z := by
  intro z; simp only [P, map_neg]; ring

/-- **Odd height.** The height is odd: `u (-z) = -u z`, since `z ^ 3` is odd. -/
theorem u_neg : ∀ z : ℂ, u (-z) = -u z := by
  intro z
  have h : (-z) ^ 3 = -(z ^ 3) := by ring
  simp only [u, h, Complex.neg_re]; ring

/-- **Height in polar form.** For real `r` and `θ`,
`u (r e^{iθ}) = (4/3) r³ cos (3θ)`, because `(r e^{iθ})³ = r³ e^{3iθ}`. -/
theorem u_polar : ∀ r θ : ℝ, u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
  4 / 3 * r ^ 3 * Real.cos (3 * θ) := by
  intro r θ
  have h : ((r : ℂ) * exp (θ * I)) ^ 3 = ((r ^ 3 : ℝ) : ℂ) * exp (((3 * θ : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  simp only [u, h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring

/-- **When the two sheets meet.** The heights at `z` and `-z` agree exactly when
`Re (z³) = 0`. Since `u (-z) = -u z`, equality means `u z = 0`. -/
theorem u_eq_u_neg_iff : ∀ z : ℂ, u z = u (-z) ↔ (z ^ 3).re = 0 := by
  intro z; rw [u_neg]; unfold u; constructor <;> intro h <;> linarith

/-- **The six rays.** For `r > 0` the heights at `z = r e^{iθ}` and at `-z` agree exactly when
`θ = π/6 + kπ/3` for an integer `k`. The hypothesis `0 < r` lets us divide by `(4/3) r³`;
then the condition is `cos (3θ) = 0`. -/
theorem u_polar_eq_iff : ∀ r θ : ℝ, 0 < r →
  (u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      u (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ↔
    ∃ k : ℤ, θ = Real.pi / 6 + k * (Real.pi / 3)) := by
  intro r θ hr
  rw [u_neg, u_polar]
  have hr3 : 0 < 4 / 3 * r ^ 3 := by positivity
  have e1 : 4 / 3 * r ^ 3 * Real.cos (3 * θ) = -(4 / 3 * r ^ 3 * Real.cos (3 * θ)) ↔
      Real.cos (3 * θ) = 0 := by
    constructor
    · intro h
      have : 4 / 3 * r ^ 3 * Real.cos (3 * θ) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hr3.ne'
    · intro h; rw [h]; ring
  rw [e1, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk / 3⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination 3 * hk⟩

/-- **The `x`-derivative of the projection.** Along the real direction,
`∂ₓP (z) = 2z - 2 z̄³`. Here `t ↦ z + t` moves `z` in the `x` direction and `conj` fixes real
`t`. -/
theorem hasDerivAt_P_x : ∀ z : ℂ, HasDerivAt (fun t : ℝ => P (z + t)) (Px z) 0 := by
  intro z
  have h : HasDerivAt (fun w : ℂ => (z + w) ^ 2 - 1 / 2 * (starRingEnd ℂ z + w) ^ 4)
      (↑2 * (z + ((0 : ℝ) : ℂ)) ^ (2 - 1) * 1 -
        1 / 2 * (↑4 * (starRingEnd ℂ z + ((0 : ℝ) : ℂ)) ^ (4 - 1) * 1)) ((0 : ℝ) : ℂ) :=
    HasDerivAt.sub (HasDerivAt.fun_pow (HasDerivAt.const_add z (hasDerivAt_id' _)) 2)
      (HasDerivAt.const_mul _
        (HasDerivAt.fun_pow (HasDerivAt.const_add _ (hasDerivAt_id' _)) 4))
  convert h.comp_ofReal using 1
  · funext t; simp only [P, map_add, Complex.conj_ofReal]
  · simp [Px]; ring

/-- **The `y`-derivative of the projection.** Along the imaginary direction,
`∂_y P (z) = 2iz + 2i z̄³`. The sign of the second term comes from `conj (t i) = -t i`. -/
theorem hasDerivAt_P_y : ∀ z : ℂ,
  HasDerivAt (fun t : ℝ => P (z + t * Complex.I)) (Py z) 0 := by
  intro z
  have h : HasDerivAt (fun w : ℂ => (z + w * I) ^ 2 - 1 / 2 * (starRingEnd ℂ z - w * I) ^ 4)
      (↑2 * (z + ((0 : ℝ) : ℂ) * I) ^ (2 - 1) * (1 * I) -
        1 / 2 * (↑4 * (starRingEnd ℂ z - ((0 : ℝ) : ℂ) * I) ^ (4 - 1) * (0 - 1 * I)))
      ((0 : ℝ) : ℂ) :=
    HasDerivAt.sub
      (HasDerivAt.fun_pow (HasDerivAt.const_add z (HasDerivAt.mul_const (hasDerivAt_id' _) I)) 2)
      (HasDerivAt.const_mul _ (HasDerivAt.fun_pow
        (HasDerivAt.sub (hasDerivAt_const _ _) (HasDerivAt.mul_const (hasDerivAt_id' _) I)) 4))
  convert h.comp_ofReal using 1
  · funext t; simp only [P, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  · simp [Py]; ring

/-- **The `x`-derivative of the height.** `∂ₓu (z) = 4 Re (z²)`, the real part of the
complex derivative `4 z²` of `(4/3) z³`. -/
theorem hasDerivAt_u_x : ∀ z : ℂ, HasDerivAt (fun t : ℝ => u (z + t)) (ux z) 0 := by
  intro z
  have h : HasDerivAt (fun w : ℂ => ((4 / 3 : ℝ) : ℂ) * (z + w) ^ 3)
      (((4 / 3 : ℝ) : ℂ) * (↑3 * (z + ((0 : ℝ) : ℂ)) ^ (3 - 1) * 1)) ((0 : ℝ) : ℂ) :=
    HasDerivAt.const_mul _ (HasDerivAt.fun_pow (HasDerivAt.const_add z (hasDerivAt_id' _)) 3)
  convert h.real_of_complex using 1
  · funext t; simp only [u, Complex.re_ofReal_mul]
  · simp only [ux, Complex.re_ofReal_mul]; simp; ring_nf

/-- **The `y`-derivative of the height.** `∂_y u (z) = Re (4 i z²) = -4 Im (z²)`. -/
theorem hasDerivAt_u_y : ∀ z : ℂ,
  HasDerivAt (fun t : ℝ => u (z + t * Complex.I)) (uy z) 0 := by
  intro z
  have h : HasDerivAt (fun w : ℂ => ((4 / 3 : ℝ) : ℂ) * (z + w * I) ^ 3)
      (((4 / 3 : ℝ) : ℂ) * (↑3 * (z + ((0 : ℝ) : ℂ) * I) ^ (3 - 1) * (1 * I))) ((0 : ℝ) : ℂ) :=
    HasDerivAt.const_mul _ (HasDerivAt.fun_pow
      (HasDerivAt.const_add z (HasDerivAt.mul_const (hasDerivAt_id' _) I)) 3)
  convert h.real_of_complex using 1
  · funext t; simp only [u, Complex.re_ofReal_mul]
  · simp only [uy, Complex.re_ofReal_mul]; simp; ring

/-- **Weak conformality at every parameter point.** With `f = (P, u)` in `ℂ × ℝ = ℝ³`,
`|f_x|² = |f_y|²` and `⟨f_x, f_y⟩ = 0`, written with the explicit partial derivatives above
(the real inner product on `ℂ` is `Re (a · conj b)`). Both identities are polynomial in
`x, y`: the first says `-16 Re z⁴ = -16 Re z⁴`, the second `8 Im z⁴ - 8 Im z⁴ = 0`. -/
theorem conformal : ∀ z : ℂ,
  ‖Px z‖ ^ 2 + ux z ^ 2 = ‖Py z‖ ^ 2 + uy z ^ 2 ∧
    (Px z * (starRingEnd ℂ) (Py z)).re + ux z * uy z = 0 := by
  intro z
  obtain ⟨x, y⟩ := z
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp only [Px, Py, ux, uy, pow_succ, pow_zero, one_mul,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> ring

/-- **The rescaled vertical gap.** For `r > 0` and `|ξ| ≤ 1`, the gap between the heights at
`rξ` and `-rξ`, divided by `r²`, is at most `8r/3`. Indeed the gap is
`(8/3) r³ |Re ξ³|` and `|Re ξ³| ≤ |ξ|³ ≤ 1`; the hypothesis `0 < r` is used to divide. -/
theorem scaled_gap_le : ∀ r : ℝ, ∀ ξ : ℂ, 0 < r → ‖ξ‖ ≤ 1 →
  |u (r * ξ) - u (-(r * ξ))| / r ^ 2 ≤ 8 * r / 3 := by
  intro r ξ hr hξ
  have hre : (((r : ℂ) * ξ) ^ 3).re = r ^ 3 * (ξ ^ 3).re := by
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hb : |(ξ ^ 3).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hξ)
  rw [u_neg, sub_neg_eq_add, div_le_iff₀ (by positivity)]
  simp only [u, hre]
  have e : 4 / 3 * (r ^ 3 * (ξ ^ 3).re) + 4 / 3 * (r ^ 3 * (ξ ^ 3).re) =
      (8 / 3 * r ^ 3) * (ξ ^ 3).re := by ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 8 / 3 * r ^ 3)
  nlinarith

/-- **The bound is attained.** At `ξ = 1` the rescaled gap equals `8r/3` (for `r > 0`). -/
theorem scaled_gap_one : ∀ r : ℝ, 0 < r →
  |u (r * 1) - u (-(r * 1))| / r ^ 2 = 8 * r / 3 := by
  intro r hr
  rw [u_neg, sub_neg_eq_add, mul_one]
  simp only [u, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [abs_of_pos (by positivity)]
  field_simp
  ring

end RicciFlow.Geometry.Surface.BranchedExampleSheets
