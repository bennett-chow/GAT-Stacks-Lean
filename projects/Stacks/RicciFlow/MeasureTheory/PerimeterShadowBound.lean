/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Elementary steps of the isoperimetric bound `|E|^{(n-1)/n} ≤ P(E) / (2√n)`

Source: Differential Geometry Stacks Project, *geometric-measure-theory/perimeter-bound*
(sections `#shadows`, `#turn-box`, `#proof`, `#three-directions`, `#finish`, `#dilation`).

The page proves, for `n ≥ 2`, that every **bounded measurable** set `E ⊆ ℝⁿ` satisfies
`|E|^{(n-1)/n} ≤ P(E) / (2√n)`. It also proves the function form
`‖u‖_{L^{n/(n-1)}} ≤ |Du| / (2√n)` for `u ∈ BV(ℝⁿ)` vanishing almost everywhere outside a
compact set. Finite perimeter alone is not enough: under the page's flux definition, `E = ℝⁿ`
has perimeter zero, since compactly supported divergences integrate to zero, yet infinite volume.
This file checks the finite-dimensional and one-variable steps of that argument.
The measure-theoretic theorem itself (approximation, Fubini, induction on `n`) is
**not proved here**.

* **Shadows of a turned box** (`shadow_mul_eq`, `shadow_chain`, `shadow_quarter_turn`).
  Turn an `a × b` rectangle (`a, b ≥ 0`) by an angle `θ ∈ [0, π/2]`. Its shadows on the
  two axes have lengths `X = a cos θ + b sin θ` and `Y = a sin θ + b cos θ`, and its
  perimeter is `P = 2(a + b)`. Then `X Y = a b + (a² + b²) sin θ cos θ`, so
  `ab ≤ XY ≤ ((X + Y)/2)²` and `(X + Y)/2 ≤ P/(2√2)`. At `θ = π/4` the last two
  steps are equalities.
* **Edges** (`abs_add_abs_le`, `shadow_sum_le`). An edge with displacement `(a, b)` has
  length `√(a² + b²) ≥ (|a| + |b|)/√2`. If a closed polygon travels at least `2X` in the
  horizontal and `2Y` in the vertical direction, then `2X + 2Y ≤ √2 · P`.
* **Line estimate** (`two_mul_abs_le_integral_abs_deriv`). For a `C¹` function `u` with
  compact support on `ℝ`, `2 |u(x)| ≤ ∫ |u'|`: integrate `u'` from the left and from
  the right of `x`.
* **Three directions** (`sum_sum_mul_eq`, `loomis_whitney_three`). The discrete
  Loomis–Whitney inequality in three directions, by two Cauchy–Schwarz steps.
* **Bookkeeping** (`exponent_bookkeeping`, `rpow_prod_le_mean`, `sum_abs_le_sqrt_mul_norm`,
  `le_div_two_sqrt`, `rpow_volume_scaling`): the exponents of the induction, the
  arithmetic–geometric mean step that produces the constant `1/(2√n)`, and the scaling
  `(rⁿ)^{(n-1)/n} = r^{n-1}` of volume against perimeter.

Contrast (**not proved here**): for disconnected sets the **spans of the bounding box** are not
controlled by perimeter. Take `[0, 1]²` and its translate by `(d, 0)` with `d > 1`. The union
has `P = 8`. Its horizontal projection has length `2`, but the horizontal span of its bounding
box is `d + 1`; the vertical span is `1`. For `d > 4` the mean `(d + 2)/2` of the two spans
already exceeds `8/(2√2) = 2√2`, and the product of the spans grows without bound. This is why
the page passes to line integrals of the variation.
-/

namespace RicciFlow.MeasureTheory.PerimeterShadowBound

/-- **Product of the shadows of a turned rectangle.** For an `a × b` rectangle turned by
the angle `θ`, the horizontal shadow is `X = a cos θ + b sin θ` and the vertical shadow
is `Y = a sin θ + b cos θ`. Their product is the area `a b` plus the correction
`(a² + b²) sin θ cos θ`. The only input is `sin² θ + cos² θ = 1`. -/
theorem shadow_mul_eq (a b θ : ℝ) :
    (a * Real.cos θ + b * Real.sin θ) * (a * Real.sin θ + b * Real.cos θ) =
      a * b + (a ^ 2 + b ^ 2) * Real.sin θ * Real.cos θ := by
  linear_combination a * b * Real.sin_sq_add_cos_sq θ

/-- **The shadow chain** `ab ≤ XY ≤ ((X + Y)/2)²` and `(X + Y)/2 ≤ P/(2√2)`.
Here `a, b ≥ 0` are the side lengths, `θ ∈ [0, π/2]` the turning angle,
`X = a cos θ + b sin θ`, `Y = a sin θ + b cos θ` the shadows and `P = 2(a + b)` the
perimeter. The angle range makes `sin θ cos θ ≥ 0`, which gives the first inequality via
`shadow_mul_eq`. The second is `(X - Y)² ≥ 0`. The third uses `cos θ + sin θ ≤ √2` and
`a + b ≥ 0`. -/
theorem shadow_chain (a b θ X Y P : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ Real.pi / 2) (hX : X = a * Real.cos θ + b * Real.sin θ)
    (hY : Y = a * Real.sin θ + b * Real.cos θ) (hP : P = 2 * (a + b)) :
    a * b ≤ X * Y ∧ X * Y ≤ ((X + Y) / 2) ^ 2 ∧ (X + Y) / 2 ≤ P / (2 * Real.sqrt 2) := by
  have hs : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ₁
  refine ⟨?_, by nlinarith [sq_nonneg (X - Y)], ?_⟩
  · rw [hX, hY, shadow_mul_eq]
    have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2) hs) hc
    linarith
  · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hcs : Real.cos θ + Real.sin θ ≤ Real.sqrt 2 := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (Real.cos θ - Real.sin θ), Real.sin_sq_add_cos_sq θ]
    have key : (Real.cos θ + Real.sin θ) * Real.sqrt 2 ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg 2)]
    have hpos : 0 < Real.sqrt 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) (by positivity), hX, hY, hP]
    nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg ha hb)]

/-- **The 45-degree turn is extremal.** At `θ = π/4` (a 45-degree turn, although the name
says quarter turn) both shadows equal `(a + b)/√2`, so
`(X + Y)/2 = P/(2√2)` and `XY = ((X + Y)/2)²`: the last two inequalities of
`shadow_chain` are equalities. No sign condition on `a, b` is needed for these
identities. -/
theorem shadow_quarter_turn (a b X Y P : ℝ)
    (hX : X = a * Real.cos (Real.pi / 4) + b * Real.sin (Real.pi / 4))
    (hY : Y = a * Real.sin (Real.pi / 4) + b * Real.cos (Real.pi / 4)) (hP : P = 2 * (a + b)) :
    X = (a + b) / Real.sqrt 2 ∧ Y = (a + b) / Real.sqrt 2 ∧
      (X + Y) / 2 = P / (2 * Real.sqrt 2) ∧ X * Y = ((X + Y) / 2) ^ 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at hX hY
  have hX' : X = (a + b) / Real.sqrt 2 := by
    rw [hX, eq_div_iff hne]
    linear_combination (a + b) / 2 * h2
  have hY' : Y = (a + b) / Real.sqrt 2 := by
    rw [hY, eq_div_iff hne]
    linear_combination (a + b) / 2 * h2
  refine ⟨hX', hY', ?_, ?_⟩
  · rw [hX', hY', hP]
    field_simp
    ring
  · rw [hX', hY']
    ring

/-- **Edge estimate** `|a| + |b| ≤ √2 · √(a² + b²)`. An edge with horizontal displacement
`a` and vertical displacement `b` has length `√(a² + b²)`; it travels `|a| + |b|` in the
two coordinate directions. Squared, the claim is `2|a||b| ≤ a² + b²`. -/
theorem abs_add_abs_le (a b : ℝ) : |a| + |b| ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- **Shadows of a polygon are bounded by its perimeter.** Let a closed polygon have
edges with displacements `(a i, b i)`, `i : Fin m`, and perimeter
`P = ∑ √(a i² + b i²)`. If the edges travel at least `2X` horizontally and `2Y`
vertically (hypotheses `hX`, `hY`: a closed curve whose shadows have lengths `X`, `Y`
crosses each shadow twice), then `2X + 2Y ≤ √2 · P`. Each edge is bounded by
`abs_add_abs_le`. -/
theorem shadow_sum_le (m : ℕ) (a b : Fin m → ℝ) (X Y : ℝ) (hX : 2 * X ≤ ∑ i, |a i|)
    (hY : 2 * Y ≤ ∑ i, |b i|) :
    2 * X + 2 * Y ≤ Real.sqrt 2 * ∑ i, Real.sqrt (a i ^ 2 + b i ^ 2) := by
  calc 2 * X + 2 * Y ≤ ∑ i, |a i| + ∑ i, |b i| := by linarith
    _ = ∑ i, (|a i| + |b i|) := Finset.sum_add_distrib.symm
    _ ≤ ∑ i, Real.sqrt 2 * Real.sqrt (a i ^ 2 + b i ^ 2) :=
        Finset.sum_le_sum fun i _ => abs_add_abs_le (a i) (b i)
    _ = Real.sqrt 2 * ∑ i, Real.sqrt (a i ^ 2 + b i ^ 2) := (Finset.mul_sum _ _ _).symm

/-- **Line estimate** `2 |u(x)| ≤ ∫ |u'|`. Let `u : ℝ → ℝ` be continuously differentiable
(`hu`) with compact support (`hsupp`). Choose `R` with the support and `x` inside
`(-R, R)`. The fundamental theorem of calculus gives `u(x) = ∫_{-R}^x u'` and
`-u(x) = ∫_x^R u'`, so `|u(x)|` is bounded by each of the two integrals of `|u'|`.
Adding them gives `2|u(x)| ≤ ∫_{-R}^R |u'| ≤ ∫_ℝ |u'|`. -/
theorem two_mul_abs_le_integral_abs_deriv (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (x : ℝ) : 2 * |u x| ≤ ∫ t, |deriv u t| := by
  obtain ⟨C, hC⟩ := (IsCompact.isBounded hsupp).exists_norm_le
  have hzero : ∀ y : ℝ, C < |y| → u y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have := hC y hmem
      rw [Real.norm_eq_abs] at this
      linarith
  set R := |C| + |x| + 1 with hR
  have hCR : C < R := by linarith [le_abs_self C, abs_nonneg x]
  have hα : u (-R) = 0 := hzero _ (by rw [abs_neg, abs_of_pos (by positivity)]; exact hCR)
  have hβ : u R = 0 := hzero _ (by rw [abs_of_pos (by positivity)]; exact hCR)
  have hxR₁ : -R ≤ x := by linarith [neg_abs_le x, abs_nonneg C]
  have hxR₂ : x ≤ R := by linarith [le_abs_self x, abs_nonneg C]
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hcont : Continuous (deriv u) := hu.continuous_deriv_one
  have habs : Continuous fun t => |deriv u t| := continuous_abs.comp hcont
  have h₁ : u x = ∫ t in -R..x, deriv u t := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun y _ => hdiff y)
      (hcont.intervalIntegrable _ _), hα, sub_zero]
  have h₂ : -u x = ∫ t in x..R, deriv u t := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun y _ => hdiff y)
      (hcont.intervalIntegrable _ _), hβ, zero_sub]
  have e₁ : |u x| ≤ ∫ t in -R..x, |deriv u t| := by
    rw [h₁]
    exact intervalIntegral.abs_integral_le_integral_abs hxR₁
  have e₂ : |u x| ≤ ∫ t in x..R, |deriv u t| := by
    rw [← abs_neg, h₂]
    exact intervalIntegral.abs_integral_le_integral_abs hxR₂
  have hadd : (∫ t in -R..x, |deriv u t|) + (∫ t in x..R, |deriv u t|) =
      ∫ t in -R..R, |deriv u t| :=
    intervalIntegral.integral_add_adjacent_intervals (habs.intervalIntegrable _ _)
      (habs.intervalIntegrable _ _)
  have hint : MeasureTheory.Integrable fun t => |deriv u t| :=
    habs.integrable_of_hasCompactSupport hsupp.deriv.abs
  have hle : (∫ t in -R..R, |deriv u t|) ≤ ∫ t, |deriv u t| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_le_integral hint
      (MeasureTheory.ae_of_all _ fun t => abs_nonneg _)
  linarith

/-- **Two directions.** For finite index types, the double sum of the product
`A₁ y · A₂ x` separates: `∑ₓ ∑_y A₁ y A₂ x = (∑ A₁)(∑ A₂)`. This is the
two-dimensional case of the page's product rule; no sign condition is needed. -/
theorem sum_sum_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A₁ : κ → ℝ) (A₂ : ι → ℝ) :
    ∑ x, ∑ y, A₁ y * A₂ x = (∑ y, A₁ y) * (∑ x, A₂ x) := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]

/-- **Three directions: the discrete Loomis–Whitney inequality.** Let
`A₁ : κ → ν → ℝ`, `A₂ : ι → ν → ℝ`, `A₃ : ι → κ → ℝ` be nonnegative arrays (the
projections of a set onto the three coordinate planes, with variables `x : ι`,
`y : κ`, `z : ν`). Then
`∑_{x,y,z} √(A₁(y,z) A₂(x,z) A₃(x,y)) ≤ √((∑ A₁)(∑ A₂)(∑ A₃))`.
Proof as on the page: for fixed `x, y`, Cauchy–Schwarz in `z` bounds
`∑_z √(A₁(y,z) A₂(x,z))` by `√(B₁ y · B₂ x)` with `B₁ y = ∑_z A₁(y,z)` and
`B₂ x = ∑_z A₂(x,z)`. Then Cauchy–Schwarz in `(x, y)` with the factor `√(A₃(x,y))`,
and `sum_sum_mul_eq` for `∑ B₁ y B₂ x`. The nonnegativity hypotheses are needed: the
square root of a negative number is `0` in Lean, and a negative entry of `A₃` can make
the right side `0` while the left side is positive. -/
theorem loomis_whitney_three {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A₁ : κ → ν → ℝ) (A₂ : ι → ν → ℝ) (A₃ : ι → κ → ℝ) (h₁ : ∀ y z, 0 ≤ A₁ y z)
    (h₂ : ∀ x z, 0 ≤ A₂ x z) (h₃ : ∀ x y, 0 ≤ A₃ x y) :
    ∑ x, ∑ y, ∑ z, Real.sqrt (A₁ y z * A₂ x z * A₃ x y) ≤
      Real.sqrt ((∑ y, ∑ z, A₁ y z) * (∑ x, ∑ z, A₂ x z) * (∑ x, ∑ y, A₃ x y)) := by
  have hB₁ : ∀ y, 0 ≤ ∑ z, A₁ y z := fun y => Finset.sum_nonneg fun z _ => h₁ y z
  have hB₂ : ∀ x, 0 ≤ ∑ z, A₂ x z := fun x => Finset.sum_nonneg fun z _ => h₂ x z
  have step₁ : ∀ x y, ∑ z, Real.sqrt (A₁ y z * A₂ x z * A₃ x y) ≤
      Real.sqrt (A₃ x y) * Real.sqrt ((∑ z, A₁ y z) * (∑ z, A₂ x z)) := by
    intro x y
    calc ∑ z, Real.sqrt (A₁ y z * A₂ x z * A₃ x y)
        = Real.sqrt (A₃ x y) * ∑ z, Real.sqrt (A₁ y z) * Real.sqrt (A₂ x z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Real.sqrt_mul (mul_nonneg (h₁ y z) (h₂ x z)), Real.sqrt_mul (h₁ y z)]
          ring
      _ ≤ Real.sqrt (A₃ x y) * (Real.sqrt (∑ z, A₁ y z) * Real.sqrt (∑ z, A₂ x z)) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ (h₁ y) (h₂ x))
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (A₃ x y) * Real.sqrt ((∑ z, A₁ y z) * (∑ z, A₂ x z)) := by
          rw [Real.sqrt_mul (hB₁ y)]
  have step₂ : ∑ x, ∑ y, Real.sqrt (A₃ x y) * Real.sqrt ((∑ z, A₁ y z) * (∑ z, A₂ x z)) ≤
      Real.sqrt (∑ x, ∑ y, A₃ x y) *
        Real.sqrt (∑ x, ∑ y, (∑ z, A₁ y z) * (∑ z, A₂ x z)) := by
    have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (ι × κ))
      (f := fun p => A₃ p.1 p.2) (g := fun p => (∑ z, A₁ p.2 z) * (∑ z, A₂ p.1 z))
      (fun p => h₃ p.1 p.2) (fun p => mul_nonneg (hB₁ p.2) (hB₂ p.1))
    simpa only [Fintype.sum_prod_type] using this
  have hS₁ : 0 ≤ ∑ y, ∑ z, A₁ y z := Finset.sum_nonneg fun y _ => hB₁ y
  have hS₂ : 0 ≤ ∑ x, ∑ z, A₂ x z := Finset.sum_nonneg fun x _ => hB₂ x
  calc ∑ x, ∑ y, ∑ z, Real.sqrt (A₁ y z * A₂ x z * A₃ x y)
      ≤ ∑ x, ∑ y, Real.sqrt (A₃ x y) * Real.sqrt ((∑ z, A₁ y z) * (∑ z, A₂ x z)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => step₁ x y
    _ ≤ _ := step₂
    _ = _ := by
        rw [sum_sum_mul_eq (fun y => ∑ z, A₁ y z) (fun x => ∑ z, A₂ x z),
          Real.sqrt_mul (mul_nonneg hS₁ hS₂), mul_comm]

/-- **Exponent bookkeeping.** For a real dimension `n > 2`:
`(1/(n-2)) · ((n-2)/(n-1)) = 1/(n-1)`, the exponent passed down in the induction on
dimension; and with the Sobolev exponent `p = n/(n-1)`, `1/(p (n-1)) = 1/n`. The
hypothesis `2 < n` keeps `n - 2`, `n - 1` and `n` nonzero. -/
theorem exponent_bookkeeping (n : ℝ) (hn : 2 < n) :
    1 / (n - 2) * ((n - 2) / (n - 1)) = 1 / (n - 1) ∧ 1 / (n / (n - 1) * (n - 1)) = 1 / n := by
  have h₂ : n - 2 ≠ 0 := (by linarith : (0 : ℝ) < n - 2).ne'
  have h₁ : n - 1 ≠ 0 := (by linarith : (0 : ℝ) < n - 1).ne'
  constructor
  · field_simp
  · rw [div_mul_cancel₀ n h₁]

/-- **Arithmetic–geometric mean.** For `n ≥ 1` nonnegative numbers `a i`,
`(∏ a i)^{1/n} ≤ (1/n) ∑ a i`. The hypothesis `0 < n` is needed: for `n = 0` the left
side is `1` and the right side is `0`. -/
theorem rpow_prod_le_mean (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∏ i, a i) ^ (1 / (n : ℝ)) ≤ 1 / (n : ℝ) * ∑ i, a i := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hw := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (n : ℝ)) a
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ => ha i)
  rwa [Real.finsetProd_rpow _ _ (fun i _ => ha i), ← Finset.mul_sum] at hw

/-- **Sum of coordinate sizes.** For `v ∈ ℝⁿ` with the Euclidean norm,
`∑ |vᵢ| ≤ √n · ‖v‖`, by Cauchy–Schwarz against the vector of ones. Pointwise this
gives `∑ |∂ᵢu| ≤ √n |∇u|`, the source of the factor `√n` in the constant. -/
theorem sum_abs_le_sqrt_mul_norm (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, |v i| ≤ Real.sqrt n * ‖v‖ := by
  have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin n)) (f := fun _ => (1 : ℝ))
    (g := fun i => v i ^ 2) (fun _ => zero_le_one) (fun i => sq_nonneg (v i))
  rw [EuclideanSpace.norm_eq]
  simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, sq_abs] using this

/-- **The constant `1/(2√n)`.** Let `n ≥ 1` and let `a i ≥ 0` (on the page,
`a i = ∫ |∂ᵢu|`). If `∑ a i ≤ √n · G` (on the page, `G = ∫ |∇u|`, by
`sum_abs_le_sqrt_mul_norm`) and `2N ≤ (∏ a i)^{1/n}` (the product estimate, with
`N = ‖u‖_{L^{n/(n-1)}}`), then `N ≤ G/(2√n)`. The step uses `rpow_prod_le_mean`. -/
theorem le_div_two_sqrt (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (N G : ℝ)
    (hsum : ∑ i, a i ≤ Real.sqrt n * G) (hN : 2 * N ≤ (∏ i, a i) ^ (1 / (n : ℝ))) :
    N ≤ G / (2 * Real.sqrt n) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have h₁ := hN.trans (rpow_prod_le_mean n hn a ha)
  have h₃ : 2 * N * n ≤ Real.sqrt n * G := by
    have := mul_le_mul_of_nonneg_right h₁ hnpos.le
    rw [show 1 / (n : ℝ) * (∑ i, a i) * n = ∑ i, a i by field_simp] at this
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hsq
  calc Real.sqrt n * (N * (2 * Real.sqrt n)) = 2 * N * n := by
        linear_combination (2 * N) * hnn
    _ ≤ Real.sqrt n * G := h₃

/-- **Scaling.** For `r ≥ 0`, `(rⁿ)^{(n-1)/n} = r^{n-1}`: the power `(n-1)/n` of the
volume `rⁿ` of a dilated set scales like its perimeter `r^{n-1}`, so the inequality
`|E|^{(n-1)/n} ≤ P(E)/(2√n)` is dilation invariant. (For `n = 0` both sides are `1`
by Lean's conventions.) -/
theorem rpow_volume_scaling (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (r ^ n) ^ (((n : ℝ) - 1) / n) = r ^ (n - 1) := by
  rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have : (n : ℝ) * (((n : ℝ) - 1) / n) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp
    rw [this, Real.rpow_natCast]

end RicciFlow.MeasureTheory.PerimeterShadowBound
