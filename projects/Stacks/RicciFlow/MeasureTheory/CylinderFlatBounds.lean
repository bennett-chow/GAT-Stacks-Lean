/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-! # Explicit calculations behind the integral flat distance of two disks

Source: Differential Geometry Stacks Project, Geometric Measure Theory, Chapter 7, §13,
"The integral flat distance", page `geometric-measure-theory/flat-distance.html`.
Write `F` for the integral flat norm. The page shows `F(δ_y - δ_x) = min{d, 2}` (`#exact`
section) and, for the pair `T_d` of oppositely oriented unit disks at heights `±d/2` with
`0 < d ≤ 1` (`#cylinder` section, `#disk-estimate` item), `F(T_d + W_d) = πd` and
`3πd / √(1 + 9d²/4) ≤ F(T_d) ≤ 3πd`.

No currents, masses or flat norms are defined here; general flat-norm theory is in Ziyang
Qin's `DifferentialGeometry` library (`FlatConvergence`, `Currents`) and is not restated. This
file proves the explicit calculations the page uses:

* `two_le_sum_abs_of_sum_eq_zero`: a nonzero integer list with zero sum has `∑ |c i| ≥ 2`
  (the remainder bound `M(A) ≥ 2` of `#exact`); `min_two_le` gives the two upper bounds.
* The test form `β = 3z dx∧dy - x dy∧dz - y dz∧dx` of `#disk-proof`, written as
  `β_p(v, w) = (-x, -y, 3z) · (v × w)`: its coordinate form (`testForm_eq`), the divergence
  `-1 - 1 + 3 = 1` of its coefficient field (`sum_deriv_testField`), its restriction to horizontal
  vectors (`testForm_of_horizontal`), the disk readings `3πd` (`disk_readings`), and the comass
  bound `|β_p(v, w)| ≤ √(1 + 9d²/4)` on the cylinder for orthonormal `v, w`
  (`abs_testForm_le_on_cylinder`).
* The constants `√(1 + 9d²/4) ≤ √13/2 < 3` and `πd < 3πd/√(1 + 9d²/4) ≤ 3πd`
  (`cylinder_constants`) and the scalar step from the test estimate of `#test-bound` to a lower
  bound (`test_estimate_lower`).
* The coordinatewise box retraction of `#retract` is a 1-Lipschitz retraction
  (`boxRetract_spec`). The radial projection onto the unit disk is not formalized here.
* The tapered wall of `#taper`: the two integrals, the slant bound, the frustum area and the
  saving `πd³/36` for `b = d²/12` (`taper_saving`).

That these numbers bound the flat norms is the page's argument and is not proved here.
-/

namespace RicciFlow.MeasureTheory.CylinderFlatBounds

open _root_.MeasureTheory

open Matrix

/-- The coefficient vector `(-x, -y, 3z)` of the test two-form `β` at the point `p = (x, y, z)`. -/
def testField (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![-p 0, -p 1, 3 * p 2]

/-- The test two-form `β = 3z dx∧dy - x dy∧dz - y dz∧dx` at `p`, evaluated on `v, w`. -/
def testForm (p v w : Fin 3 → ℝ) : ℝ := testField p ⬝ᵥ v ⨯₃ w

/-- The coordinatewise nearest-point map onto the box `∏ i, [a i, b i]`. -/
def boxRetract {n : ℕ} (a b x : Fin n → ℝ) : Fin n → ℝ := fun i => max (a i) (min (b i) (x i))


/-- **A nonzero zero-sum integer list has total mass at least two** (`#exact`).
Let `c : Fin n → ℤ` record the integer multiplicities of a zero-dimensional current at `n`
points. If the signed count `∑ i, c i` is zero and `c ≠ 0`, the mass `∑ i, |c i|` is at least
`2`. Proof: `|c i| = c i + 2 max(-c i, 0)`, so the zero sum makes the mass even, and `c ≠ 0`
makes it positive. On the page this gives `M(A) ≥ 2` for every nonzero remainder `A` in a
decomposition `δ_y - δ_x = A + ∂B`; the currents themselves are not formalized here. -/
theorem two_le_sum_abs_of_sum_eq_zero {n : ℕ} (c : Fin n → ℤ) (hsum : (∑ i, c i) = 0) (hc : c ≠ 0) :
    2 ≤ ∑ i, |c i| := by
  have hdecomp : ∀ i, |c i| = c i + 2 * max (-c i) 0 := by
    intro i
    rcases le_total 0 (c i) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by omega)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by omega)]; ring
  have hsplit : ∑ i, |c i| = 2 * ∑ i, max (-c i) 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hdecomp i), Finset.sum_add_distrib, hsum,
      ← Finset.mul_sum, zero_add]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have h1 : 1 ≤ |c i| := Int.one_le_abs hi
  have h2 : |c i| ≤ ∑ j, |c j| :=
    Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
  omega

/-- The two competitors for `δ_y - δ_x` (`#exact`): the value `min{d, 2}` is at most the length
`d` of the joining segment (take `A = 0`) and at most the mass `2` of the pair (take `B = 0`).
Only these two scalar inequalities are proved here. -/
theorem min_two_le (d : ℝ) :
    min d 2 ≤ d ∧ min d 2 ≤ 2 := by
  exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- The test form in coordinates (`#disk-proof`): with `p = (x, y, z)`,
`β(v, w) = 3z (v₀w₁ - v₁w₀) - x (v₁w₂ - v₂w₁) - y (v₂w₀ - v₀w₂)`, that is
`β = 3z dx∧dy - x dy∧dz - y dz∧dx`, since `(v × w)₂, (v × w)₀, (v × w)₁` are the values of
`dx∧dy, dy∧dz, dz∧dx` on `(v, w)`. -/
theorem testForm_eq (p v w : Fin 3 → ℝ) :
    testForm p v w = 3 * p 2 * (v 0 * w 1 - v 1 * w 0) - p 0 * (v 1 * w 2 - v 2 * w 1)
      - p 1 * (v 2 * w 0 - v 0 * w 2) := by
  simp only [testForm, testField, cross_apply, vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring

/-- The exterior derivative of `β` (`#disk-proof`): for a two-form `V₀ dy∧dz + V₁ dz∧dx +
V₂ dx∧dy` on `ℝ³` the derivative is `(∂₀V₀ + ∂₁V₁ + ∂₂V₂) dx∧dy∧dz`. For `V = (-x, -y, 3z)` the
three partial derivatives `-1, -1, 3` add up to `1`, the page's `dβ = (3 - 1 - 1) dx∧dy∧dz`.
Each partial derivative is taken by moving only the `i`-th coordinate of `p`. -/
theorem sum_deriv_testField (p : Fin 3 → ℝ) :
    (∑ i : Fin 3, deriv (fun t => testField (Function.update p i t) i) (p i)) = 1 := by
  simp [testField, Fin.sum_univ_three]
  norm_num

/-- On horizontal vectors (`v₂ = w₂ = 0`, tangent to the disks) only the term `3z dx∧dy` of `β`
survives: `β_p(v, w) = 3 p₂ (v₀w₁ - v₁w₀)`. -/
theorem testForm_of_horizontal (p v w : Fin 3 → ℝ) (hv : v 2 = 0) (hw : w 2 = 0) :
    testForm p v w = 3 * p 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [testForm_eq, hv, hw]
  ring

/-- The two disk readings of `β` (`#disk-proof`): the top disk at height `d/2` with upward
normal contributes `3 (d/2) π` and the bottom disk at height `-d/2` with downward normal
contributes `3 (-d/2)(-π)`; together `3πd`. This is the arithmetic only; the integrals of
`3z dx∧dy` over the oriented disks are not formalized here. -/
theorem disk_readings (d : ℝ) :
    3 * (d / 2) * Real.pi + 3 * (-(d / 2)) * (-Real.pi) = 3 * Real.pi * d := by
  ring

/-- For orthonormal `v, w` in `ℝ³` (with the dot product `⬝ᵥ`) the cross product `v × w` is a
unit vector: `|v × w|² = |v|²|w|² - (v·w)² = 1` (Mathlib's `cross_dot_cross`). -/
theorem cross_dot_cross_self_eq_one (v w : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hvw : v ⬝ᵥ w = 0) :
    v ⨯₃ w ⬝ᵥ v ⨯₃ w = 1 := by
  rw [cross_dot_cross, dotProduct_comm w v, hv, hw, hvw]
  ring

/-- Cauchy–Schwarz for three coordinates: `(V ⬝ᵥ u)² ≤ (V ⬝ᵥ V) (u ⬝ᵥ u)`.
The difference is the sum of the three squares `(V i u j - V j u i)²` (Lagrange's identity). -/
theorem sq_dotProduct_le (V u : Fin 3 → ℝ) : (V ⬝ᵥ u) ^ 2 ≤ (V ⬝ᵥ V) * (u ⬝ᵥ u) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (V 0 * u 1 - V 1 * u 0), sq_nonneg (V 0 * u 2 - V 2 * u 0),
    sq_nonneg (V 1 * u 2 - V 2 * u 1)]


/-- **Pointwise comass bound for `β`** (`#disk-proof`). For orthonormal `v, w`,
`β_p(v, w) = (-x, -y, 3z) · (v × w)` with `v × w` a unit vector, so by Cauchy–Schwarz
`|β_p(v, w)| ≤ √(x² + y² + 9z²)`. Orthonormality is used only through `|v × w| = 1`. -/
theorem abs_testForm_le_sqrt (p v w : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hvw : v ⬝ᵥ w = 0) :
    |testForm p v w| ≤ √(p 0 ^ 2 + p 1 ^ 2 + 9 * p 2 ^ 2) := by
  apply Real.abs_le_sqrt
  have h := sq_dotProduct_le (testField p) (v ⨯₃ w)
  have hV : testField p ⬝ᵥ testField p = p 0 ^ 2 + p 1 ^ 2 + 9 * p 2 ^ 2 := by
    simp only [testField, vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    ring
  rw [cross_dot_cross_self_eq_one v w hv hw hvw, mul_one, hV] at h
  exact h

/-- **Comass of `β` on the cylinder** (`#disk-proof`). If `x² + y² ≤ 1` and `|z| ≤ d/2`, then for
orthonormal `v, w`: `|β_p(v, w)| ≤ √(1 + 9d²/4)`. The horizontal bound controls `x² + y²` and
the height bound gives `9z² ≤ 9d²/4`. -/
theorem abs_testForm_le_on_cylinder (d : ℝ) (p v w : Fin 3 → ℝ) (hxy : p 0 ^ 2 + p 1 ^ 2 ≤ 1)
    (hz : |p 2| ≤ d / 2) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hvw : v ⬝ᵥ w = 0) :
    |testForm p v w| ≤ √(1 + 9 * d ^ 2 / 4) := by
  refine (abs_testForm_le_sqrt p v w hv hw hvw).trans (Real.sqrt_le_sqrt ?_)
  have h := mul_le_mul hz hz (abs_nonneg (p 2)) ((abs_nonneg (p 2)).trans hz)
  nlinarith [sq_abs (p 2)]

/-- **The constants of the disk estimate** (`#disk-estimate`, `#disk-proof`). For `0 < d ≤ 1`, with
`s = √(1 + 9d²/4)`: `s ≤ √13/2 < 3`; hence the lower bound `3πd/s` of `F(T_d)` is strictly larger
than `πd = F(T_d + W_d)` and at most the upper bound `3πd` (this uses `s ≥ 1`). Also `d/2 ≤ 1`, so
the height test `z dx∧dy` has comass at most `1` on the cylinder. Only these real inequalities
are proved; the flat norms themselves are not formalized here. -/
theorem cylinder_constants (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    √(1 + 9 * d ^ 2 / 4) ≤ √13 / 2 ∧ √13 / 2 < 3 ∧
      Real.pi * d < 3 * Real.pi * d / √(1 + 9 * d ^ 2 / 4) ∧
      3 * Real.pi * d / √(1 + 9 * d ^ 2 / 4) ≤ 3 * Real.pi * d ∧ d / 2 ≤ 1 := by
  have hs1 : 1 ≤ √(1 + 9 * d ^ 2 / 4) := by
    have := Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity : (0 : ℝ) ≤ 9 * d ^ 2 / 4))
    rwa [Real.sqrt_one] at this
  have h13 : (√13 / 2) ^ 2 = 13 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs2 : √(1 + 9 * d ^ 2 / 4) ≤ √13 / 2 := by
    rw [Real.sqrt_le_iff, h13]
    exact ⟨by positivity, by nlinarith⟩
  have h3 : √13 / 2 < 3 := by
    have : √13 < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpd : 0 < Real.pi * d := mul_pos Real.pi_pos hd0
  have hspos : 0 < √(1 + 9 * d ^ 2 / 4) := by linarith
  refine ⟨hs2, h3, ?_, ?_, by linarith⟩
  · rw [lt_div_iff₀ hspos]
    nlinarith [mul_lt_mul_of_pos_left (hs2.trans_lt h3) hpd]
  · rw [div_le_iff₀ hspos]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hpd.le]

/-- **Reading off a lower bound from the test estimate** (`#test-bound`). If a test reading `r`
satisfies `|r| ≤ F · m` with `m > 0` (on the page `F` is the flat norm and `m` the larger of the
comass bounds of the form and of its derivative), then `|r|/m ≤ F`, and `|r| ≤ F` when `m ≤ 1`.
The nonnegativity of `F` needed for the second claim follows from the hypothesis. With
`r = 3πd`, `m = √(1 + 9d²/4)` this gives the lower bound of `#disk-estimate`; with `m = 1` it
gives the page's `F(∂B_d) ≥ πd` and `2π ≤ F(S_d)` (`#disks-up`). Only this scalar step is
proved; the test estimate for currents is not formalized here. -/
theorem test_estimate_lower (r F m : ℝ) (hm : 0 < m) (h : |r| ≤ F * m) :
    |r| / m ≤ F ∧ (m ≤ 1 → |r| ≤ F) := by
  have hF : 0 ≤ F := by
    by_contra hF
    have := mul_neg_of_neg_of_pos (not_le.mp hF) hm
    linarith [abs_nonneg r]
  refine ⟨(div_le_iff₀ hm).mpr h, fun hm1 => ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hm1 hF]

/-- The nearest-point map `t ↦ max a (min b t)` onto `[a, b]` is 1-Lipschitz (`#retract`):
`|clamp s - clamp t| ≤ |s - t|`. The map is the nearest-point projection onto `[a, b]` only when
`a ≤ b`; the nonexpanding inequality itself holds for all real `a, b`. -/
theorem abs_clamp_sub_le (a b s t : ℝ) :
    |max a (min b s) - max a (min b t)| ≤ |s - t| := by
  have h1 := abs_max_sub_max_le_max a (min b s) a (min b t)
  have h2 := abs_min_sub_min_le_max b s b t
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min b s - min b t))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (s - t))] at h2
  exact h1.trans h2

/-- **The box retraction is a 1-Lipschitz retraction** (`#box`, `#retract`). For a box
`∏ i, [a i, b i]` with `a i ≤ b i`, the coordinatewise nearest-point map `boxRetract a b` lands
in the box, fixes every point of the box, and does not increase squared Euclidean distance:
`∑ (Px_i - Py_i)² ≤ ∑ (x_i - y_i)²`, because each coordinate difference does not increase.
For the cylinder of `#disk-proof` the horizontal factor is the radial projection onto the unit
disk; that factor is not formalized here. -/
theorem boxRetract_spec {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    (∀ x i, boxRetract a b x i ∈ Set.Icc (a i) (b i)) ∧
      (∀ x, (∀ i, x i ∈ Set.Icc (a i) (b i)) → boxRetract a b x = x) ∧
      ∀ x y, (∑ i, (boxRetract a b x i - boxRetract a b y i) ^ 2) ≤ ∑ i, (x i - y i) ^ 2 := by
  refine ⟨fun x i => ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩, fun x hx => ?_,
    fun x y => Finset.sum_le_sum fun i _ => ?_⟩
  · funext i
    simp only [boxRetract, min_eq_right (hx i).2, max_eq_right (hx i).1]
  · exact sq_le_sq.mpr (abs_clamp_sub_le (a i) (b i) (x i) (y i))

/-- **The two averages of the tapered wall** (`#taper`). The wall has `d > 0` and `0 < b < 1`, so
the radius `1 - bt` at the vertical fraction `t` from a rim to the middle stays positive. Then
`∫₀¹ (1 - bt)² dt = 1 - b + b²/3` is the average cross-section area divided by `π` and
`∫₀¹ (1 - bt) dt = 1 - b/2` is the average circumference divided by `2π`. Only these algebraic
identities extend to every real `b`; for `b > 1` the radius `1 - b` is negative (at `b = 3` it is
`-2`) and the geometric reading fails. -/
theorem taper_integrals (b : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - b * t) ^ 2) = 1 - b + b ^ 2 / 3 ∧
      (∫ t in (0 : ℝ)..1, (1 - b * t)) = 1 - b / 2 := by
  constructor
  · have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => t - b * t ^ 2 + b ^ 2 * t ^ 3 / 3) ((1 - b * x) ^ 2) x := by
      intro x _
      have := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul b)).add
        (((hasDerivAt_pow 3 x).const_mul (b ^ 2)).div_const 3)
      convert this using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  · have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => t - b * t ^ 2 / 2) (1 - b * x) x := by
      intro x _
      have := (hasDerivAt_id' x).sub (((hasDerivAt_pow 2 x).const_mul b).div_const 2)
      convert this using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring

/-- The slant length bound of `#taper`, by squaring: for `d > 0` and every real `b`,
`√(d² + 4b²) ≤ d + 2b²/d`, since `(d + 2b²/d)² = d² + 4b² + (2b²/d)²`. -/
theorem sqrt_slant_le (d b : ℝ) (hd : 0 < d) :
    √(d ^ 2 + 4 * b ^ 2) ≤ d + 2 * b ^ 2 / d := by
  have he : 2 * b ^ 2 / d * d = 2 * b ^ 2 := div_mul_cancel₀ _ hd.ne'
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg hd.le (div_nonneg (by positivity) hd.le), ?_⟩
  nlinarith [sq_nonneg (2 * b ^ 2 / d)]

/-- The two truncated cones of `#taper`: each has radii `1` and `1 - b` and slant length
`√((d/2)² + b²)`, so lateral area `π(1 + (1 - b))√((d/2)² + b²)`; the two together have area
`2π(1 - b/2)√(d² + 4b²)` (average circumference times the total slant length). The geometric
range is `d > 0`, `0 < b < 1`; only the algebraic identity extends to every real `d, b` (at `b = 3`
the middle radius is `-2` and the right side is negative). The area formula for a cone frustum
itself is not formalized here. -/
theorem frustum_two_halves (d b : ℝ) :
    2 * (Real.pi * (1 + (1 - b)) * √((d / 2) ^ 2 + b ^ 2))
      = 2 * Real.pi * (1 - b / 2) * √(d ^ 2 + 4 * b ^ 2) := by
  have h : √(d ^ 2 + 4 * b ^ 2) = 2 * √((d / 2) ^ 2 + b ^ 2) := by
    rw [show d ^ 2 + 4 * b ^ 2 = 2 ^ 2 * ((d / 2) ^ 2 + b ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h]
  ring

/-- **The tapered wall saves at least `πd³/36`** (`#taper`). For `0 < d ≤ 1` and
`b = d²/12`: `0 < b < 1`, `b² ≤ b`, the volume saving bound `2πdb/3` minus the wall increase bound
`4πb²/d` is exactly `πd³/36`, and the new competitor — wall area `2π(1 - b/2)√(d² + 4b²)` plus
volume `πd(1 - b + b²/3)` — is at most `3πd - πd³/36 < 3πd`. The proof bounds the slant length
by `sqrt_slant_le`; the factor `1 - b/2 ≤ 1` the page drops is kept. That this sum bounds
`F(T_d)` is the page's argument and is not formalized here. -/
theorem taper_saving (d b : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hb : b = d ^ 2 / 12) :
    0 < b ∧ b < 1 ∧ b ^ 2 ≤ b ∧
      2 * Real.pi * d * b / 3 - 4 * Real.pi * b ^ 2 / d = Real.pi * d ^ 3 / 36 ∧
      2 * Real.pi * (1 - b / 2) * √(d ^ 2 + 4 * b ^ 2) + Real.pi * d * (1 - b + b ^ 2 / 3)
        ≤ 3 * Real.pi * d - Real.pi * d ^ 3 / 36 ∧
      3 * Real.pi * d - Real.pi * d ^ 3 / 36 < 3 * Real.pi * d := by
  subst hb
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hb0 : 0 < d ^ 2 / 12 := div_pos (pow_pos hd0 2) (by norm_num)
  have hpi := Real.pi_pos
  have hid : 2 * Real.pi * d * (d ^ 2 / 12) / 3 - 4 * Real.pi * (d ^ 2 / 12) ^ 2 / d
      = Real.pi * d ^ 3 / 36 := by
    field_simp
    ring
  have hs := sqrt_slant_le d (d ^ 2 / 12) hd0
  have hs' : 2 * (d ^ 2 / 12) ^ 2 / d = d ^ 3 / 72 := by
    field_simp
    ring
  rw [hs'] at hs
  have hc : 0 ≤ 2 * Real.pi * (1 - d ^ 2 / 12 / 2) := mul_nonneg (by positivity) (by linarith)
  have hwall := mul_le_mul_of_nonneg_left hs hc
  have hd3 : 0 < Real.pi * d ^ 3 := mul_pos hpi (pow_pos hd0 3)
  refine ⟨hb0, by linarith, by nlinarith, hid, ?_, by linarith⟩
  have key : 0 ≤ Real.pi * d ^ 3 * (4 / 36 - d ^ 2 / 864) := mul_nonneg hd3.le (by linarith)
  nlinarith [hwall, key]

end RicciFlow.MeasureTheory.CylinderFlatBounds
