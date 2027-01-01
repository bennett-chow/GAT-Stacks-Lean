/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-! # Holomorphic vector fields on the projective line and on the square torus

Source: Differential Geometry Stacks Project, complex geometry, foundations,
*Holomorphic maps and fields*
(`/threetheorems/complex-geometry/foundations/holomorphic-maps-and-fields.html`), passages
`#projective-line`, `#projective-zeros-answer`, `#dilation`, `#coefficient-bound`, `#liouville`,
`#torus` and `#torus-scalar-map-answer`.

Cover the projective line `ℂℙ¹` by the chart `z` near `0` and the chart `w = 1 / z` near `∞`.
A holomorphic vector field `V = a(z) ∂_z` on the `z`-chart has, in the `w`-chart, the coefficient
`(dw/dz) · a(z) = -z⁻² a(z) = -w² a(1/w)`, since `ι(z) = z⁻¹` has derivative `-z⁻²`
(`chart_change`). We check:

* **Quadratic fields extend.** For `a(z) = a₀ + a₁ z + a₂ z²` the `w`-coefficient is
  `-a₀ w² - a₁ w - a₂`, a polynomial in `w`, hence holomorphic at the pole `w = 0`
  (`quadratic_chart`). The field `∂_z` has a zero of order two at `∞` (its `w`-coefficient `-w²`
  has value `0`, first derivative `0` and second derivative `-2`), while `z² ∂_z` has the constant
  `w`-coefficient `-1` (`chart_zero_orders`).
* **Only quadratic fields extend.** If the `w`-coefficient is bounded by `B` on the punctured
  disc `0 < |w| ≤ r`, then `|a(z)| ≤ B |z|²` for `|z| ≥ 1/r` (`growth_of_chart_bound`). By the
  Cauchy estimate `|a⁽ᵐ⁾(0) / m!| ≤ M / Rᵐ` on circles `|w| = R` (`norm_taylorCoeff_le`), growth
  `|a| ≤ C |z|²` forces `a⁽ᵐ⁾(0) = 0` for `m ≥ 3` (`iteratedDeriv_eq_zero_of_growth`), so the
  Taylor series of the entire function `a` stops at degree two (`eq_quadratic_of_growth`,
  `eq_quadratic_of_chart_bound`).
* **The dilation field.** The flow of `z ∂_z` is `z ↦ eᵗ z`; its velocity at time `t` is `eᵗ z`,
  and in the `w`-chart it reads `w ↦ e⁻ᵗ w`, so it fixes both poles (`dilation_flow`).
* **The square torus.** With `Λ = ℤ + iℤ`, multiplication by `c` maps `Λ` into itself exactly when
  `c ∈ Λ` (`mul_mem_gaussianLattice_iff`); for `c = 1 + i` the length factor is
  `|c| = √2` (`norm_one_add_I`). An entire function with periods `1` and `i` is constant
  (`eq_of_periodic`), so the coefficient of a holomorphic vector field on `ℂ / Λ`, lifted to `ℂ`,
  is constant.

Holomorphy of the field at the pole is encoded here through the hypotheses actually used: a bound
on the `w`-coefficient near `w = 0` (for the converse), or an explicit polynomial formula in `w`
(for the forward direction). The manifold structure of `ℂℙ¹` and of the torus is not built here.
-/

namespace RicciFlow.Complex.ProjectiveVectorFields

open scoped Nat

/-! ### The chart change at the pole -/

/-- **Chart change of a vector field.** The chart `w = ι(z) = z⁻¹` has complex derivative
`-(z²)⁻¹` at `z ≠ 0` (the hypothesis `z ≠ 0` is used only here), so the field `a(z) ∂_z` has
`w`-coefficient `ι'(z) a(z) = -(z²)⁻¹ a(z)`; rewritten in the variable `w = z⁻¹` this is
`-w² a(1/w)`. -/
theorem chart_change (a : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun z : ℂ => z⁻¹) (-(z ^ 2)⁻¹) z ∧
      -(z ^ 2)⁻¹ * a z = -(z⁻¹) ^ 2 * a ((z⁻¹)⁻¹) :=
  ⟨hasDerivAt_inv hz, by rw [inv_inv, inv_pow]⟩

/-- **Quadratic fields extend over the pole.** For `a(z) = a₀ + a₁ z + a₂ z²` and `w ≠ 0`, the
`w`-coefficient `-w² a(1/w)` equals the polynomial `-a₀ w² - a₁ w - a₂`; the right side is
holomorphic at `w = 0`, so the field extends to `ℂℙ¹`. The hypothesis `w ≠ 0` is used to cancel
`w · w⁻¹ = 1`. -/
theorem quadratic_chart (a₀ a₁ a₂ w : ℂ) (hw : w ≠ 0) :
    -w ^ 2 * (a₀ + a₁ * w⁻¹ + a₂ * (w⁻¹) ^ 2) = -a₀ * w ^ 2 - a₁ * w - a₂ := by
  have h : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  linear_combination (-a₁ * w - a₂ * (w * w⁻¹ + 1)) * h

/-- **Orders of the zeros at the pole.** The field `∂_z` (`a = 1`) has `w`-coefficient `-w²`,
whose value and first derivative vanish at `w = 0` while its second derivative is `-2 ≠ 0`: a
zero of order two at `∞`. The field `z² ∂_z` has `w`-coefficient `-w² (w⁻¹)² = -1` for `w ≠ 0`,
which extends as the nonvanishing constant `-1`. -/
theorem chart_zero_orders :
    (fun w : ℂ => -w ^ 2) 0 = 0 ∧ deriv (fun w : ℂ => -w ^ 2) 0 = 0 ∧
      iteratedDeriv 2 (fun w : ℂ => -w ^ 2) 0 = -2 ∧
      ∀ w : ℂ, w ≠ 0 → -w ^ 2 * (w⁻¹) ^ 2 = -1 := by
  have h1 : ∀ w : ℂ, HasDerivAt (fun w : ℂ => -w ^ 2) (-(2 * w)) w := fun w => by
    simpa using (hasDerivAt_pow 2 w).fun_neg
  have hd : deriv (fun w : ℂ => -w ^ 2) = fun w => -(2 * w) := funext fun w => (h1 w).deriv
  have h2 : HasDerivAt (fun w : ℂ => -(2 * w)) (-2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).fun_neg
  refine ⟨by simp, by rw [hd]; simp, ?_, fun w hw => ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact h2.deriv
  · rw [inv_pow, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hw)]

/-! ### Cauchy coefficient bound and the converse -/

/-- **Cauchy coefficient bound** (the passage `#coefficient-bound`). If `a` is entire and
`‖a w‖ ≤ M` on the circle `‖w‖ = R` with `R > 0`, then the `m`-th Taylor coefficient of `a` at
`0`, namely `a⁽ᵐ⁾(0) / m!`, has norm at most `M / Rᵐ`. This is Mathlib's Cauchy estimate
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, divided by `m!`. -/
theorem norm_taylorCoeff_le (a : ℂ → ℂ) (ha : Differentiable ℂ a) (m : ℕ) (R M : ℝ)
    (hR : 0 < R) (hM : ∀ w : ℂ, ‖w‖ = R → ‖a w‖ ≤ M) :
    ‖iteratedDeriv m a 0 / (Nat.factorial m : ℂ)‖ ≤ M / R ^ m := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) m hR
    ha.diffContOnCl (fun w hw => hM w (by simpa using hw))
  have hf : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  calc ‖iteratedDeriv m a 0‖ ≤ (m ! : ℝ) * M / R ^ m := h
    _ = M / R ^ m * (m ! : ℝ) := by ring

/-- **Quadratic growth kills the higher Taylor coefficients.** If `a` is entire and
`‖a z‖ ≤ C ‖z‖²` whenever `‖z‖ ≥ R₀`, then `a⁽ᵐ⁾(0) = 0` for every `m ≥ 3`. On the circle
`‖w‖ = R ≥ max R₀ 1` the Cauchy estimate gives `‖a⁽ᵐ⁾(0)‖ Rᵐ ≤ m! C R²`, hence
`‖a⁽ᵐ⁾(0)‖ R ≤ m! C` because `R³ ≤ Rᵐ`; letting `R → ∞` forces `a⁽ᵐ⁾(0) = 0`. The hypothesis
`m ≥ 3` is needed: `a = z²` satisfies the growth bound and has `a⁽²⁾(0) = 2`. -/
theorem iteratedDeriv_eq_zero_of_growth (a : ℂ → ℂ) (ha : Differentiable ℂ a) (C R₀ : ℝ)
    (h : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖a z‖ ≤ C * ‖z‖ ^ 2) (m : ℕ) (hm : 3 ≤ m) :
    iteratedDeriv m a 0 = 0 := by
  by_contra hne
  have hε : 0 < ‖iteratedDeriv m a 0‖ := norm_pos_iff.mpr hne
  set ε := ‖iteratedDeriv m a 0‖ with hεdef
  have key : ∀ R : ℝ, max R₀ 1 ≤ R → ε * R ≤ m ! * C := by
    intro R hR
    have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
    have hR0 : 0 < R := by linarith
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) m hR0
      ha.diffContOnCl (C := C * R ^ 2) (fun w hw => by
        have hw' : ‖w‖ = R := by simpa using hw
        rw [← hw']
        exact h w (by rw [hw']; exact le_trans (le_max_left _ _) hR))
    rw [← hεdef, le_div_iff₀ (by positivity)] at hc
    have hpow : R ^ 3 ≤ R ^ m := pow_le_pow_right₀ hR1 hm
    have hmain : ε * R * R ^ 2 ≤ m ! * C * R ^ 2 :=
      calc ε * R * R ^ 2 = ε * R ^ 3 := by ring
        _ ≤ ε * R ^ m := mul_le_mul_of_nonneg_left hpow hε.le
        _ ≤ m ! * (C * R ^ 2) := hc
        _ = m ! * C * R ^ 2 := by ring
    exact le_of_mul_le_mul_right hmain (by positivity)
  have h1 := key (max (max R₀ 1) ((m ! * C) / ε + 1)) (le_max_left _ _)
  have h2 : (m ! * C) / ε + 1 ≤ max (max R₀ 1) ((m ! * C) / ε + 1) := le_max_right _ _
  have h3 : ε * ((m ! * C) / ε + 1) = m ! * C + ε := by
    rw [mul_add, mul_comm ε, div_mul_cancel₀ _ hε.ne', mul_one]
  nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]

/-- **Entire functions of quadratic growth are quadratic polynomials.** If `a` is entire and
`‖a z‖ ≤ C ‖z‖²` for `‖z‖ ≥ R₀`, then `a(z) = a₀ + a₁ z + a₂ z²` for all `z`. The Taylor series
of `a` at `0` converges to `a` on all of `ℂ` (`Complex.taylorSeries_eq_of_entire'`) and its
terms of degree `≥ 3` vanish by `iteratedDeriv_eq_zero_of_growth`. -/
theorem eq_quadratic_of_growth (a : ℂ → ℂ) (ha : Differentiable ℂ a)
    (h : ∃ C R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖a z‖ ≤ C * ‖z‖ ^ 2) :
    ∃ a₀ a₁ a₂ : ℂ, ∀ z : ℂ, a z = a₀ + a₁ * z + a₂ * z ^ 2 := by
  obtain ⟨C, R₀, h⟩ := h
  refine ⟨iteratedDeriv 0 a 0, iteratedDeriv 1 a 0, iteratedDeriv 2 a 0 / 2, fun z => ?_⟩
  have hs := Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) ha
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    rw [iteratedDeriv_eq_zero_of_growth a ha C R₀ h n (by simpa using hn)]
    simp)] at hs
  rw [← hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, sub_zero]
  ring

/-- **A bounded `w`-coefficient gives quadratic growth.** If the `w`-coefficient `-w² a(1/w)` of
the field `a(z) ∂_z` is bounded by `B` on the punctured disc `0 < ‖w‖ ≤ r` (with `r > 0`), then
`‖a z‖ ≤ B ‖z‖²` for `‖z‖ ≥ 1/r`: put `w = 1/z`, so `‖w‖² ‖a z‖ ≤ B`. The hypothesis `r > 0`
is needed: for `r = 0` the bound on `w` is empty while `1/r = 0` would demand the estimate
everywhere. -/
theorem growth_of_chart_bound (a : ℂ → ℂ) (B r : ℝ) (hr : 0 < r)
    (hb : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ r → ‖-w ^ 2 * a w⁻¹‖ ≤ B) :
    ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖a z‖ ≤ B * ‖z‖ ^ 2 := by
  intro z hz
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr hr) hz
  have hw := hb z⁻¹ (by rw [norm_inv]; positivity)
    (by rw [norm_inv]; exact inv_le_of_inv_le₀ hr hz)
  rw [inv_inv, norm_mul, norm_neg, norm_pow, norm_inv] at hw
  calc ‖a z‖ = ‖z‖ ^ 2 * ((‖z‖⁻¹) ^ 2 * ‖a z‖) := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ ‖z‖ ^ 2 * B := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = B * ‖z‖ ^ 2 := mul_comm _ _

/-- **Holomorphic fields on `ℂℙ¹` are quadratic** (the passage `#projective-line`). If `a` is
entire and the `w`-coefficient `-w² a(1/w)` of `a(z) ∂_z` stays bounded near the pole
(`‖·‖ ≤ B` on `0 < ‖w‖ ≤ r`, `r > 0`), then `a(z) = a₀ + a₁ z + a₂ z²`. A field that extends
holomorphically over `∞` has a continuous, hence locally bounded, `w`-coefficient; that
implication is the reason for the hypothesis and is not proved here. -/
theorem eq_quadratic_of_chart_bound (a : ℂ → ℂ) (ha : Differentiable ℂ a) (B r : ℝ)
    (hr : 0 < r) (hb : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ r → ‖-w ^ 2 * a w⁻¹‖ ≤ B) :
    ∃ a₀ a₁ a₂ : ℂ, ∀ z : ℂ, a z = a₀ + a₁ * z + a₂ * z ^ 2 :=
  eq_quadratic_of_growth a ha ⟨B, r⁻¹, growth_of_chart_bound a B r hr hb⟩

/-! ### The dilation field `z ∂_z` -/

/-- **Flow of the dilation field** (the passage `#dilation`). The flow of `z ∂_z` is
`φₜ(z) = eᵗ z`: its velocity at time `t` is `eᵗ z`, the coefficient of the field at `φₜ(z)`.
In the chart `w = z⁻¹` the flow acts by `w ↦ e⁻ᵗ w`, so it fixes `0` and `∞`. The identity
`(eᵗ z)⁻¹ = e⁻ᵗ z⁻¹` holds for every `z` (both sides are `0` at `z = 0`). -/
theorem dilation_flow (t : ℝ) (z : ℂ) :
    ((Real.exp t : ℂ) * z)⁻¹ = (Real.exp (-t) : ℂ) * z⁻¹ ∧
      HasDerivAt (fun s : ℝ => (Real.exp s : ℂ) * z) ((Real.exp t : ℂ) * z) t := by
  refine ⟨by rw [mul_inv, Real.exp_neg, Complex.ofReal_inv], ?_⟩
  exact (Real.hasDerivAt_exp t).ofReal_comp.mul_const z

/-! ### The square torus `ℂ / (ℤ + iℤ)` -/

/-- The Gaussian lattice `Λ = ℤ + iℤ = {m + n i : m, n ∈ ℤ}` in `ℂ`; the square torus is
`ℂ / Λ`. -/
def gaussianLattice : Set ℂ := {z | ∃ m n : ℤ, z = m + n * Complex.I}

/-- Membership in the Gaussian lattice, by definition. -/
theorem mem_gaussianLattice {z : ℂ} :
    z ∈ gaussianLattice ↔ ∃ m n : ℤ, z = m + n * Complex.I :=
  Iff.rfl

/-- **Which scalar maps descend to the square torus** (the passage `#torus-scalar-map-answer`).
Multiplication by `c` maps `Λ = ℤ + iℤ` into itself exactly when `c ∈ Λ`. Necessity: `1 ∈ Λ`, so
`c = c · 1 ∈ Λ`. Sufficiency: `(p + q i)(m + n i) = (pm - qn) + (pn + qm) i`, using `i² = -1`. -/
theorem mul_mem_gaussianLattice_iff (c : ℂ) :
    (∀ l ∈ gaussianLattice, c * l ∈ gaussianLattice) ↔ c ∈ gaussianLattice := by
  constructor
  · intro h
    simpa using h 1 (mem_gaussianLattice.mpr ⟨1, 0, by simp⟩)
  · rintro hc l hl
    obtain ⟨p, q, rfl⟩ := mem_gaussianLattice.mp hc
    obtain ⟨m, n, rfl⟩ := mem_gaussianLattice.mp hl
    refine mem_gaussianLattice.mpr ⟨p * m - q * n, p * n + q * m, ?_⟩
    push_cast
    linear_combination ((q : ℂ) * n) * Complex.I_sq

/-- The scalar `c = 1 + i ∈ Λ` multiplies lengths by `|1 + i| = √2`. -/
theorem norm_one_add_I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  norm_num

/-- **Doubly periodic entire functions are constant** (the passage `#torus`). If `a` is entire
with `a(z + 1) = a(z)` and `a(z + i) = a(z)`, then every value of `a` is a value on the compact
unit square `{s + t i : s, t ∈ [0, 1]}` (subtract `⌊Re z⌋ + ⌊Im z⌋ i`), so `a` is bounded and
Liouville's theorem (`Differentiable.apply_eq_apply_of_bounded`) makes it constant. Hence a
holomorphic vector field on the square torus has constant coefficient. -/
theorem eq_of_periodic (a : ℂ → ℂ) (ha : Differentiable ℂ a) (h1 : ∀ z, a (z + 1) = a z)
    (hI : ∀ z, a (z + Complex.I) = a z) (z w : ℂ) : a z = a w := by
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ''
    (Set.Icc 0 1 ×ˢ Set.Icc 0 1) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have p1 : Function.Periodic a 1 := h1
  have pI : Function.Periodic a Complex.I := hI
  have hsub : Set.range a ⊆ a '' K := by
    rintro _ ⟨u, rfl⟩
    refine ⟨u - (⌊u.re⌋ : ℂ) * 1 - (⌊u.im⌋ : ℂ) * Complex.I,
      ⟨(Int.fract u.re, Int.fract u.im),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩, ?_⟩
    · apply Complex.ext <;> simp
    · rw [pI.sub_int_mul_eq, p1.sub_int_mul_eq]
  have hb : Bornology.IsBounded (Set.range a) :=
    ((hK.image ha.continuous).isBounded).subset hsub
  exact ha.apply_eq_apply_of_bounded hb z w

end RicciFlow.Complex.ProjectiveVectorFields
