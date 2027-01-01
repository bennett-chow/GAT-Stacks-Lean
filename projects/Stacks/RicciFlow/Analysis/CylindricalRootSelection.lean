/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-! # Elementary steps in selecting a curve by polynomial inequalities

Source: the lesson "Selecting a curve by polynomial inequalities",
page `geometric-analysis/harmonic-maps/choosing.html` of the Differential Geometry Stacks
Project. The lesson builds a cylindrical decomposition of space adapted to finitely many real
polynomials and uses it to choose a point on each nearby level of a polynomial. This file checks
the explicit elementary steps of that construction. The induction over the variables, the
implicit function theorem for simple roots and the final smooth monotone selection
(item `#result`) are not proved here.

* `abs_lt_of_monic_root` (fold-out `#bounded`, "Check the bound at infinity and the limit
  argument"). A real root `Y` of a monic polynomial `Y ^ d + ∑_{j < d} c_j Y ^ j` whose lower
  coefficients satisfy `|c_j| ≤ B` obeys `|Y| < B + 2`. This is the bound that keeps real
  roots from entering from infinity. Mathlib's Cauchy bound
  `Polynomial.IsRoot.norm_lt_cauchyBound` gives the sharper `|Y| < B + 1` for a monic
  polynomial; it is cited, not reproved.
* `derivative_X_sub_C_pow_mul`, `eval_repeated_factor`, `repeated_factor_eval_ne_zero` and
  `rootMultiplicity_derivative` (fold-out `#repeated`, "Why divide by a greatest common
  divisor?"). If `P = (Y - a) ^ k R` with `k ≥ 1` and `R(a) ≠ 0`, then
  `∂_Y P = (Y - a) ^ (k - 1) (k R + (Y - a) R')`, the last factor takes the value `k R(a) ≠ 0`
  at `a`, and `a` has multiplicity exactly `k - 1` in `∂_Y P`. For `k = 1` this multiplicity
  is zero: `∂_Y P (a) = R(a) ≠ 0`, so `a` is not a root of `∂_Y P`; it remains one exactly when
  `k ≥ 2`. The last statement is Mathlib's `Polynomial.derivative_rootMultiplicity_of_root`
  applied to `P`.
* `example_root_order`, `example_root_set`, `example_cuts` (section `#proof` and its figure
  `#roots`). For `0 < h < 1` the roots of `y ^ 2 - h` and `y - 1` are, in increasing order,
  `-√h < √h < 1`; the midpoint `(√h + 1) / 2` of the gap between `√h` and `1` has
  `y ^ 2 - h > 0` and `y - 1 < 0`. At `h = 1` two graphs meet and at `h = 0` the two roots of
  `y ^ 2 - h` coincide.
* `pos_or_neg_of_ne_zero` (section `#division`, "Continuity gives constant signs in each gap").
  A continuous real function without zeros on a preconnected set has one strict sign there.
* `hasDerivAt_iff_sq` (fold-out `#derivative`, "How do we express a sign of a derivative using
  only polynomials?"). `g'(h) = b` holds if and only if for every `ε > 0` there is `η > 0` such
  that `(g (h + k) - g h - b k) ^ 2 < ε ^ 2 k ^ 2` whenever `0 < k ^ 2 < η ^ 2`. The statement
  is proved for `h + k` ranging over all of `ℝ`. The page's version with `h + k` in an open
  interval `(u, v)` containing `h` follows by shrinking `η` to `min η (min (h - u) (v - h))`:
  then `|k| < η` forces `h + k ∈ (u, v)`. That reduction is not stated separately here.

The monotone-coordinates length bound of the fold-out `#finite-length` is a separate step
(the Kurdyka length steps for the page `geometric-analysis/harmonic-maps/polynomial.html`)
and is not repeated here. The method is the cylindrical algebraic decomposition of George
Collins, as the page records.
-/

namespace RicciFlow.Analysis.CylindricalRootSelection

open Polynomial

/-- **Real roots of a monic polynomial are bounded by its coefficients.**
Let `Y` be a real root of the monic polynomial `Y ^ d + ∑_{j < d} c j * Y ^ j`, and suppose the
lower coefficients satisfy `|c j| ≤ B` for every `j < d`. Then `|Y| < B + 2`.

The proof follows the page. If `|Y| ≤ 1` there is nothing to prove, since `B ≥ |c 0| ≥ 0`
(when `d = 0` the equation reads `1 = 0`, so the claim is vacuous). If `|Y| > 1`, the triangle
inequality gives `|Y| ^ d ≤ B ∑_{j < d} |Y| ^ j = B (|Y| ^ d - 1) / (|Y| - 1)`, the geometric sum,
so `(|Y| - 1) |Y| ^ d ≤ B |Y| ^ d` and `|Y| ≤ B + 1`. Mathlib's
`Polynomial.IsRoot.norm_lt_cauchyBound` gives the sharper `|Y| < B + 1`. -/
theorem abs_lt_of_monic_root {d : ℕ} {B : ℝ} {c : ℕ → ℝ} (hc : ∀ j < d, |c j| ≤ B) {Y : ℝ}
    (hY : Y ^ d + (∑ j ∈ Finset.range d, c j * Y ^ j) = 0) : |Y| < B + 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hY
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0 hd)
  by_cases hY1 : |Y| ≤ 1
  · linarith
  have h1 : 1 < |Y| := not_le.mp hY1
  have hYd : |Y| ^ d ≤ B * ∑ j ∈ Finset.range d, |Y| ^ j := by
    have hneg : Y ^ d = -(∑ j ∈ Finset.range d, c j * Y ^ j) := by linarith
    calc |Y| ^ d = |Y ^ d| := (abs_pow Y d).symm
      _ = |∑ j ∈ Finset.range d, c j * Y ^ j| := by rw [hneg, abs_neg]
      _ ≤ ∑ j ∈ Finset.range d, |c j * Y ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range d, B * |Y| ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_range.mp hj)) (by positivity)
      _ = B * ∑ j ∈ Finset.range d, |Y| ^ j := (Finset.mul_sum _ _ _).symm
  have hgeom : (∑ j ∈ Finset.range d, |Y| ^ j) * (|Y| - 1) = |Y| ^ d - 1 := geom_sum_mul _ _
  have h2 : (|Y| - 1) * |Y| ^ d ≤ B * |Y| ^ d := by
    calc (|Y| - 1) * |Y| ^ d ≤ (|Y| - 1) * (B * ∑ j ∈ Finset.range d, |Y| ^ j) :=
          mul_le_mul_of_nonneg_left hYd (by linarith)
      _ = B * (|Y| ^ d - 1) := by rw [← hgeom]; ring
      _ ≤ B * |Y| ^ d := mul_le_mul_of_nonneg_left (by linarith) hB
  have hpos : 0 < |Y| ^ d := by positivity
  have h3 := le_of_mul_le_mul_right h2 hpos
  linarith

/-- **Derivative of a polynomial with a repeated factor.**
For `k ≥ 1`, a real number `a` and a real polynomial `R`, the derivative of `(X - a) ^ k * R` is
`(X - a) ^ (k - 1) * (k R + (X - a) R')`. The hypothesis `1 ≤ k` is needed: for `k = 0` the left
side is `R'` but the right side is `(X - a) R'`. -/
theorem derivative_X_sub_C_pow_mul {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (R : ℝ[X]) :
    derivative ((X - C a) ^ k * R) =
      (X - C a) ^ (k - 1) * (C (k : ℝ) * R + (X - C a) * derivative R) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
  ring

/-- **Value of the remaining factor at the repeated root.** The factor `k R + (X - a) R'` left
after removing `(X - a) ^ (k - 1)` from the derivative takes the value `k R(a)` at `a`. -/
theorem eval_repeated_factor (k : ℕ) (a : ℝ) (R : ℝ[X]) :
    (C (k : ℝ) * R + (X - C a) * derivative R).eval a = k * R.eval a := by
  simp

/-- **The remaining factor does not vanish at the root.** If `k ≥ 1` and `R(a) ≠ 0`, then the
factor `k R + (X - a) R'` is nonzero at `a`, because its value there is `k R(a)`. -/
theorem repeated_factor_eval_ne_zero {k : ℕ} (hk : 1 ≤ k) {a : ℝ} {R : ℝ[X]}
    (hR : R.eval a ≠ 0) : (C (k : ℝ) * R + (X - C a) * derivative R).eval a ≠ 0 := by
  rw [eval_repeated_factor]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hR

/-- **The derivative keeps exactly `k - 1` copies of the root.** If `k ≥ 1` and `R(a) ≠ 0`, the
root `a` of `(X - a) ^ k * R` has multiplicity `k`, and `a` has multiplicity exactly `k - 1`
in its derivative. For `k = 1` that is multiplicity zero: the derivative takes the value
`R(a) ≠ 0` at `a`; `a` is a root of the derivative exactly when `k ≥ 2`. Thus the greatest
common divisor of `P` and `P'` contains exactly `k - 1` copies of `X - a`, and
`P / gcd(P, P')` has `a` as a simple root. The multiplicity of the derivative is Mathlib's
`Polynomial.derivative_rootMultiplicity_of_root`; the multiplicity `k` of `P` uses
`R(a) ≠ 0` through `Polynomial.rootMultiplicity_mul_X_sub_C_pow`. -/
theorem rootMultiplicity_derivative {k : ℕ} (hk : 1 ≤ k) {a : ℝ} {R : ℝ[X]}
    (hR : R.eval a ≠ 0) : (derivative ((X - C a) ^ k * R)).rootMultiplicity a = k - 1 := by
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hR
  have hP : ((X - C a) ^ k * R).rootMultiplicity a = k := by
    rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow hR0,
      rootMultiplicity_eq_zero (show ¬R.IsRoot a from hR), zero_add]
  have hroot : ((X - C a) ^ k * R).IsRoot a := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change ((X - C a) ^ (m + 1) * R).eval a = 0
    simp
  rw [derivative_rootMultiplicity_of_root hroot, hP]

/-- **The two-variable example: order of the roots and the midpoint choice.**
For `0 < h < 1` the real roots of `y ^ 2 - h` and `y - 1` satisfy `-√h < √h < 1`. The midpoint
`y = (√h + 1) / 2` of the gap between `√h` and `1` lies strictly inside that gap, and there
`y ^ 2 - h > 0` and `y - 1 < 0`. Both hypotheses are used: `0 < h` separates `-√h` from `√h`
and `h < 1` separates `√h` from `1`. -/
theorem example_root_order {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    -Real.sqrt h < Real.sqrt h ∧ Real.sqrt h < (Real.sqrt h + 1) / 2 ∧
      (Real.sqrt h + 1) / 2 < 1 ∧ 0 < ((Real.sqrt h + 1) / 2) ^ 2 - h ∧
      (Real.sqrt h + 1) / 2 - 1 < 0 := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr h0
  have hs1 : Real.sqrt h < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt h0.le h1
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt h0.le
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith⟩
  nlinarith [mul_pos (sub_pos.mpr hs1) (by linarith : (0 : ℝ) < 3 * Real.sqrt h + 1)]

/-- **The two-variable example: the roots together.** For `h ≥ 0` the real zeros of the product
`(y ^ 2 - h) (y - 1)` are exactly `-√h`, `√h` and `1`. -/
theorem example_root_set {h : ℝ} (h0 : 0 ≤ h) :
    {y : ℝ | (y ^ 2 - h) * (y - 1) = 0} = {-Real.sqrt h, Real.sqrt h, 1} := by
  ext y
  change (y ^ 2 - h) * (y - 1) = 0 ↔ y = -Real.sqrt h ∨ y = Real.sqrt h ∨ y = 1
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt h0
  have key : y ^ 2 = h ↔ y = Real.sqrt h ∨ y = -Real.sqrt h := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hsq]
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, key]
  tauto

/-- **The two cuts of the example.** At `h = 1` the upper root `√h` of `y ^ 2 - h` meets the root
`1` of `y - 1`, and at `h = 0` the two roots `±√h` of `y ^ 2 - h` coincide. -/
theorem example_cuts : Real.sqrt 1 = 1 ∧ -Real.sqrt 0 = Real.sqrt 0 := by
  exact ⟨Real.sqrt_one, by simp⟩

/-- **Constant sign on a gap.** Let `f` be a real function continuous on a preconnected set `I`
(for example an open interval of the line, or a connected piece of a decomposition) with no
zero in `I`. Then either `f > 0` throughout `I` or `f < 0` throughout `I`. Continuity and
preconnectedness enter through the intermediate value theorem
`IsPreconnected.intermediate_value`. -/
theorem pos_or_neg_of_ne_zero {α : Type*} [TopologicalSpace α] {I : Set α}
    (hI : IsPreconnected I) {f : α → ℝ} (hf : ContinuousOn f I) (hne : ∀ x ∈ I, f x ≠ 0) :
    (∀ x ∈ I, 0 < f x) ∨ (∀ x ∈ I, f x < 0) := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  simp only [not_forall, not_lt, exists_prop] at h1 h2
  obtain ⟨x, hx, hfx⟩ := h1
  obtain ⟨y, hy, hfy⟩ := h2
  obtain ⟨z, hz, hfz⟩ := hI.intermediate_value hx hy hf ⟨hfx, hfy⟩
  exact hne z hz hfz

/-- **A derivative in polynomial form.** For `g : ℝ → ℝ` and real `h`, `b`, the function `g` has
derivative `b` at `h` if and only if for every `ε > 0` there is `η > 0` such that
`(g (h + k) - g h - b k) ^ 2 < ε ^ 2 k ^ 2` for every real `k` with `0 < k ^ 2 < η ^ 2`.
Squares replace the absolute values of the difference-quotient definition, so the condition is
built from polynomial inequalities in `ε`, `η`, `k`, `b` and the two values of `g`. Here `k`
ranges over all of `ℝ`. For `h + k` restricted to an open interval `(u, v)` containing `h`,
shrink `η` to `min η (min (h - u) (v - h))`; that reduction is not stated separately here. -/
theorem hasDerivAt_iff_sq {g : ℝ → ℝ} {h b : ℝ} :
    HasDerivAt g b h ↔ ∀ ε > 0, ∃ η > 0, ∀ k : ℝ, 0 < k ^ 2 → k ^ 2 < η ^ 2 →
      (g (h + k) - g h - b * k) ^ 2 < ε ^ 2 * k ^ 2 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  simp only [Real.norm_eq_abs, smul_eq_mul]
  constructor
  · intro H ε hε
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (H (half_pos hε))
    refine ⟨η, hη, fun k hk0 hkη => ?_⟩
    have hk : |k| < η := by
      have hk' := sq_lt_sq.mp hkη
      rwa [abs_of_pos hη] at hk'
    have hkd : dist k 0 < η := by rwa [Real.dist_eq, sub_zero]
    have hb := hball hkd
    have hkne : k ≠ 0 := by
      rintro rfl
      simp at hk0
    have hkpos : 0 < |k| := abs_pos.mpr hkne
    have hεk : 0 < ε * |k| := mul_pos hε hkpos
    have hlt : |g (h + k) - g h - k * b| < |ε * k| := by
      rw [abs_mul, abs_of_pos hε]
      linarith
    have hsq := sq_lt_sq.mpr hlt
    rw [mul_pow, show k * b = b * k by ring] at hsq
    exact hsq
  · intro H c hc
    obtain ⟨η, hη, hk⟩ := H c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨η, hη, fun k hkd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hkd
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hk2 : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk0))
    have hkη : k ^ 2 < η ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hη]
      exact hkd
    have h1 := hk k hk2 hkη
    rw [← mul_pow, sq_lt_sq, abs_mul, abs_of_pos hc, show b * k = k * b by ring] at h1
    exact h1.le

end RicciFlow.Analysis.CylindricalRootSelection
