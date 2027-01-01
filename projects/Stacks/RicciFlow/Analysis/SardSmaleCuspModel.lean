/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-! # The plane model behind one perturbation for two equations

Source: Gauge Theory, "One perturbation for two equations"
(`gauge-theory/sard-smale/`, sections `#example`, `#cusp`, `#proof`, `#nested`, `#theorem`).

The page compares two maps of the plane,
`F(s, x) = (s, x³ - 3 s x)` and `F₀(s, x) = (s, x²)`.
Both keep the first coordinate, so `F` has derivative `(u, v) ↦ (u, h_s u + h_x v)` with
`h(s, x) = x³ - 3 s x`, and a point is critical exactly when `h_x = 3 (x² - s)` vanishes.
We write `cubic s x` for `h(s, x)`.

What is proved here.
* `hasDerivAt_cubic`: the `x`-derivative of `cubic s` is `3 (x² - s)`.
* `cubic_critical_value_iff`: `(s, y)` is the image of a point with `3 (x² - s) = 0` if and only
  if `s ≥ 0` and `y² = 4 s³` (the cusp). `square_critical_value_iff`: for `x ↦ x²` with
  derivative `2 x`, the critical values are exactly `y = 0` (the line).
* `cube_sub_turning_height_factor`: `x³ - 3 r² x - 2 r³ = (x + r)² (x - 2 r)` for all real `r`, `x`.
  `cubic_turning_heights`: `cubic (r²) (-r) = 2 r³` and `cubic (r²) r = -2 r³`.
* Root counts. For `s ≤ 0` the map `cubic s` is strictly increasing and every value has exactly
  one preimage. For `s = r²` and `|y| < 2 r³` there are three distinct preimages, located in
  `(-2r, -r)`, `(-r, r)` and `(r, 2r)` by the intermediate value theorem. For `r ≥ 0` and
  `|y| > 2 r³` there is exactly one preimage. (That there are at most three preimages in the
  middle case is not proved here.)
* The widget numbers: at `s = 0.64` the derivative vanishes at `x = -0.8`, where the cubic has
  value `1.024`; the target `(0.64, 0.5)` is a regular value of both maps.
* `surjective_localForm_iff`: for linear maps `A : R → C` and `B : K → C`, the map
  `(u, v) ↦ (u, A u + B v)` is onto `R × C` if and only if `B` is onto. This is the page's test
  for the local form `f(s, x) = (s, h(s, x))` with `A = D_s h` and `B = D_x h`.
* `open_inter_iInter_nonempty`: in a Baire space (for instance a complete metric space), a
  nonempty open set meets every countable intersection of open dense sets. The variant
  `open_inter_iInter_iInter_nonempty` merges countably many countable lists, as for countably
  many maps. `rat_irrational_dense_disjoint` records the page's warning: the rationals and the
  irrationals are both dense in `ℝ` but have no common point, so density alone is not enough.

The Sard–Smale theorem itself, the Fredholm local form and the closedness of the critical image
are not proved here.
-/

namespace RicciFlow.Analysis.SardSmaleCuspModel

/-- The second component `h(s, x) = x³ - 3 s x` of the plane map `F(s, x) = (s, h(s, x))`. -/
def cubic (s x : ℝ) : ℝ := x ^ 3 - 3 * s * x

/-- The `x`-derivative of `h(s, x) = x³ - 3 s x` is `3 (x² - s)`. A point `(s, x)` is critical
for `F` exactly when this number vanishes. -/
theorem hasDerivAt_cubic (s x : ℝ) : HasDerivAt (cubic s) (3 * (x ^ 2 - s)) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 3 - 3 * s * y)
      (((3 : ℕ) : ℝ) * x ^ (3 - 1) - 3 * s * 1) x :=
    HasDerivAt.sub (hasDerivAt_pow 3 x) (HasDerivAt.const_mul (3 * s) (hasDerivAt_id x))
  have e : ((3 : ℕ) : ℝ) * x ^ 2 - 3 * s * 1 = 3 * (x ^ 2 - s) := by
    push_cast
    ring
  exact HasDerivAt.congr_deriv h e

/-- `x ↦ x³ - 3 s x` is continuous, since it is differentiable everywhere. -/
theorem continuous_cubic (s : ℝ) : Continuous (cubic s) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cubic s x).continuousAt

/-- The cubic is odd in `x`: `h(s, -x) = -h(s, x)`. -/
theorem cubic_neg (s x : ℝ) : cubic s (-x) = -cubic s x := by
  unfold cubic
  ring

/-- Difference of two values of the cubic at the same `s`:
`h(s, x) - h(s, z) = (x - z) (x² + x z + z² - 3 s)`. -/
theorem cubic_sub_cubic (s x z : ℝ) :
    cubic s x - cubic s z = (x - z) * (x ^ 2 + x * z + z ^ 2 - 3 * s) := by
  unfold cubic
  ring

/-- The critical values of `F(s, x) = (s, x³ - 3 s x)` form the cusp `s ≥ 0`, `y² = 4 s³`.
Forward: a critical point has `s = x²`, hence `y = x³ - 3 x² x = -2 x³` and `y² = 4 x⁶ = 4 s³`.
Backward: with `r = √s`, the equation `y² = 4 r⁶` gives `y = 2 r³` (critical point `x = -r`) or
`y = -2 r³` (critical point `x = r`). -/
theorem cubic_critical_value_iff (s y : ℝ) :
    (∃ x, cubic s x = y ∧ 3 * (x ^ 2 - s) = 0) ↔ (0 ≤ s ∧ y ^ 2 = 4 * s ^ 3) := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    have hs : s = x ^ 2 := by linarith
    subst hs
    exact ⟨sq_nonneg x, by unfold cubic; ring⟩
  · rintro ⟨hs, hy⟩
    obtain ⟨r, -, rfl⟩ : ∃ r, 0 ≤ r ∧ s = r ^ 2 :=
      ⟨Real.sqrt s, Real.sqrt_nonneg s, (Real.sq_sqrt hs).symm⟩
    have hfac : (y - 2 * r ^ 3) * (y + 2 * r ^ 3) = 0 := by
      have e : (y - 2 * r ^ 3) * (y + 2 * r ^ 3) = y ^ 2 - 4 * (r ^ 2) ^ 3 := by ring
      rw [e, hy, sub_self]
    rcases mul_eq_zero.1 hfac with h | h
    · refine ⟨-r, ?_, by ring⟩
      unfold cubic
      linear_combination -h
    · refine ⟨r, ?_, by ring⟩
      unfold cubic
      linear_combination -h

/-- The critical values of `F₀(s, x) = (s, x²)` form the line `y = 0`: the derivative `2 x`
vanishes only at `x = 0`, whose value is `0`. There is no condition on `s`. -/
theorem square_critical_value_iff (y : ℝ) : (∃ x : ℝ, x ^ 2 = y ∧ 2 * x = 0) ↔ y = 0 := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    have h0 : x = 0 := by linarith
    subst h0
    ring
  · rintro rfl
    exact ⟨0, by ring, by ring⟩

/-- Factorization at the upper turning height: `x³ - 3 r² x - 2 r³ = (x + r)² (x - 2 r)`.
For `r > 0` the value `2 r³` of `x ↦ x³ - 3 r² x` has the double root `-r` and the simple
root `2 r`. The identity holds for all real `r` and `x`. -/
theorem cube_sub_turning_height_factor (r x : ℝ) :
    x ^ 3 - 3 * r ^ 2 * x - 2 * r ^ 3 = (x + r) ^ 2 * (x - 2 * r) := by
  ring

/-- The two turning heights of `x ↦ x³ - 3 r² x`: the value `2 r³` at `x = -r` and the value
`-2 r³` at `x = r`. -/
theorem cubic_turning_heights (r : ℝ) :
    cubic (r ^ 2) (-r) = 2 * r ^ 3 ∧ cubic (r ^ 2) r = -2 * r ^ 3 := by
  constructor <;> (unfold cubic; ring)

/-- For `s ≤ 0` the cubic `x ↦ x³ - 3 s x` is strictly increasing. For `a < b` the difference
`h(s, b) - h(s, a) = (b - a)(a² + a b + b² - 3 s)` is positive, because
`a² + a b + b² = (3 (a + b)² + (b - a)²) / 4 > 0` and `-3 s ≥ 0`. -/
theorem strictMono_cubic_of_nonpos {s : ℝ} (hs : s ≤ 0) : StrictMono (cubic s) := by
  intro a b hab
  have hpos : 0 < b ^ 2 + b * a + a ^ 2 - 3 * s := by
    nlinarith [sq_nonneg (a + b), pow_pos (sub_pos.2 hab) 2]
  have hd : 0 < cubic s b - cubic s a := by
    rw [cubic_sub_cubic]
    exact mul_pos (sub_pos.2 hab) hpos
  linarith

/-- Every real value is taken by `x ↦ x³ - 3 s x`. With `M = |y| + 3 |s| + 1` one has
`h(s, M) ≥ M ≥ |y|` and `h(s, -M) = -h(s, M) ≤ -|y|`; the intermediate value theorem on
`[-M, M]` gives a preimage. -/
theorem exists_cubic_eq (s y : ℝ) : ∃ x, cubic s x = y := by
  obtain ⟨M, hM⟩ : ∃ M, M = |y| + 3 * |s| + 1 := ⟨_, rfl⟩
  have hy0 := abs_nonneg y
  have hs0 := abs_nonneg s
  have hs1 := le_abs_self s
  have hM1 : 1 ≤ M := by linarith
  have h3 : 0 ≤ M * (M ^ 2 - 3 * s - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hup : |y| ≤ cubic s M := by
    unfold cubic
    nlinarith
  have hlo : cubic s (-M) ≤ -|y| := by
    rw [cubic_neg]
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -M ≤ M by linarith)
    (continuous_cubic s).continuousOn
    (show y ∈ Set.Icc (cubic s (-M)) (cubic s M) from
      Set.mem_Icc.2 ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
  exact ⟨x, hx⟩

/-- For `s ≤ 0` every value `y` has exactly one real preimage under `x ↦ x³ - 3 s x`:
existence by `exists_cubic_eq`, uniqueness by strict monotonicity. -/
theorem existsUnique_cubic_eq_of_nonpos {s : ℝ} (hs : s ≤ 0) (y : ℝ) :
    ∃! x, cubic s x = y := by
  obtain ⟨x, hx⟩ := exists_cubic_eq s y
  exact ⟨x, hx, fun z hz => (strictMono_cubic_of_nonpos hs).injective (hz.trans hx.symm)⟩

/-- Between the turning heights there are three distinct preimages. If `|y| < 2 r³` (which
forces `r > 0`), then `x³ - 3 r² x = y` has solutions `x₁ ∈ (-2r, -r)`, `x₂ ∈ (-r, r)` and
`x₃ ∈ (r, 2r)`. The cubic takes the values `-2r³, 2r³, -2r³, 2r³` at `-2r, -r, r, 2r`, and the
intermediate value theorem applies on each of the three intervals. -/
theorem exists_three_cubic_roots {r y : ℝ} (hy : |y| < 2 * r ^ 3) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      cubic (r ^ 2) x₁ = y ∧ cubic (r ^ 2) x₂ = y ∧ cubic (r ^ 2) x₃ = y := by
  have hr : 0 < r := by
    by_contra h
    have h' : r ≤ 0 := not_lt.mp h
    nlinarith [mul_nonneg (neg_nonneg.2 h') (sq_nonneg r), abs_nonneg y]
  have hc := continuous_cubic (r ^ 2)
  have hm2 : cubic (r ^ 2) (-(2 * r)) = -2 * r ^ 3 := by unfold cubic; ring
  have hp2 : cubic (r ^ 2) (2 * r) = 2 * r ^ 3 := by unfold cubic; ring
  obtain ⟨hm1, hp1⟩ := cubic_turning_heights r
  have hy1 : -(2 * r ^ 3) < y := by linarith [neg_abs_le y]
  have hy2 : y < 2 * r ^ 3 := by linarith [le_abs_self y]
  obtain ⟨x₁, ⟨-, h12⟩, hx₁⟩ := intermediate_value_Ioo (show -(2 * r) ≤ -r by linarith)
    hc.continuousOn
    (show y ∈ Set.Ioo (cubic (r ^ 2) (-(2 * r))) (cubic (r ^ 2) (-r)) by
      rw [hm2, hm1]; exact Set.mem_Ioo.2 ⟨by linarith, by linarith⟩)
  obtain ⟨x₂, ⟨h21, h22⟩, hx₂⟩ := intermediate_value_Ioo' (show -r ≤ r by linarith) hc.continuousOn
    (show y ∈ Set.Ioo (cubic (r ^ 2) r) (cubic (r ^ 2) (-r)) by
      rw [hm1, hp1]; exact Set.mem_Ioo.2 ⟨by linarith, by linarith⟩)
  obtain ⟨x₃, ⟨h31, -⟩, hx₃⟩ := intermediate_value_Ioo (show r ≤ 2 * r by linarith) hc.continuousOn
    (show y ∈ Set.Ioo (cubic (r ^ 2) r) (cubic (r ^ 2) (2 * r)) by
      rw [hp1, hp2]; exact Set.mem_Ioo.2 ⟨by linarith, by linarith⟩)
  exact ⟨x₁, x₂, x₃, by linarith, by linarith, hx₁, hx₂, hx₃⟩

/-- Beyond the turning heights every preimage lies beyond `±2r`. Let `r ≥ 0`,
`|y| > 2 r³` and `x³ - 3 r² x = y`. If `y > 0` then `x > 2r`, because
`(x + r)² (x - 2r) = y - 2 r³ > 0`; if `y < 0` then `x < -2r`, by the same identity at `-x`. -/
theorem side_of_cubic_eq {r y z : ℝ} (hr : 0 ≤ r) (hy : 2 * r ^ 3 < |y|)
    (hz : cubic (r ^ 2) z = y) : (2 * r < z ∧ 0 < y) ∨ (z < -(2 * r) ∧ y < 0) := by
  unfold cubic at hz
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy
    refine Or.inl ⟨?_, by linarith⟩
    by_contra h
    have h' : 0 ≤ 2 * r - z := by linarith [not_lt.mp h]
    nlinarith [mul_nonneg (sq_nonneg (z + r)) h']
  · rw [abs_of_neg hy0] at hy
    refine Or.inr ⟨?_, hy0⟩
    by_contra h
    have h' : 0 ≤ 2 * r + z := by linarith [not_lt.mp h]
    nlinarith [mul_nonneg (sq_nonneg (-z + r)) h']

/-- Beyond the turning heights there is exactly one preimage. For `r ≥ 0` and `|y| > 2 r³` the
equation `x³ - 3 r² x = y` has exactly one real solution. Two solutions `z`, `x` lie on the same
side, beyond `2r` or below `-2r` (`side_of_cubic_eq`), so `z² + z x + x² - 3 r² > 0`, and the
difference formula `cubic_sub_cubic` forces `z = x`. The hypothesis `r ≥ 0` is needed: for
`r = -1` and `y = 0` there are three solutions `0, ±√3`. -/
theorem existsUnique_cubic_eq_of_lt_abs {r y : ℝ} (hr : 0 ≤ r) (hy : 2 * r ^ 3 < |y|) :
    ∃! x, cubic (r ^ 2) x = y := by
  obtain ⟨x, hx⟩ := exists_cubic_eq (r ^ 2) y
  refine ⟨x, hx, fun z hz => ?_⟩
  have hd := cubic_sub_cubic (r ^ 2) z x
  rw [hz, hx, sub_self] at hd
  have hpos : 0 < z ^ 2 + z * x + x ^ 2 - 3 * r ^ 2 := by
    rcases side_of_cubic_eq hr hy hz with ⟨hz1, hy1⟩ | ⟨hz1, hy1⟩ <;>
      rcases side_of_cubic_eq hr hy hx with ⟨hx1, hy2⟩ | ⟨hx1, hy2⟩
    · nlinarith [mul_pos (sub_pos.2 hz1) (by linarith : (0 : ℝ) < z + 2 * r),
        mul_pos (by linarith : (0 : ℝ) < z) (by linarith : (0 : ℝ) < x), sq_nonneg x,
        sq_nonneg r]
    · linarith
    · linarith
    · nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * r) - z)
          (by linarith : (0 : ℝ) < 2 * r - z),
        mul_pos_of_neg_of_neg (by linarith : z < 0) (by linarith : x < 0), sq_nonneg x,
        sq_nonneg r]
  rcases mul_eq_zero.1 hd.symm with h | h
  · linarith
  · linarith

/-- The widget at `s = 0.64 = 0.8²`: the derivative `3 (x² - 0.64)` vanishes at `x = -0.8`,
and the cubic there has the local maximum value `(-0.8)³ - 3 · 0.64 · (-0.8) = 1.024`. -/
theorem widget_local_max : cubic 0.64 (-0.8) = 1.024 ∧ 3 * ((-0.8 : ℝ) ^ 2 - 0.64) = 0 := by
  constructor <;> norm_num [cubic]

/-- The target `(0.64, 0.5)` of the widget is a regular value of both maps: it is not a critical
value of `F`, since `0.5² = 0.25 ≠ 1.048576 = 4 · 0.64³`, and not a critical value of `F₀`,
since `0.5 ≠ 0`. -/
theorem widget_target_regular :
    (¬ ∃ x : ℝ, cubic 0.64 x = 0.5 ∧ 3 * (x ^ 2 - 0.64) = 0) ∧
      ¬ ∃ x : ℝ, x ^ 2 = 0.5 ∧ 2 * x = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (cubic_critical_value_iff 0.64 0.5).1 h
    norm_num at h'
  · have h' := (square_critical_value_iff 0.5).1 h
    norm_num at h'

/-- The local-form test. Let `A : R → C` and `B : K → C` be linear (in the page,
`A = D_s h` and `B = D_x h`). The map `T(u, v) = (u, A u + B v)` from `R × K` to `R × C` is onto
if and only if `B` is onto. Given `(a, b)` one must take `u = a` and then solve
`B v = b - A a`; for the converse, take `a = 0`. -/
theorem surjective_localForm_iff {𝕜 R K C : Type*} [Semiring 𝕜] [AddCommMonoid R]
    [Module 𝕜 R] [AddCommMonoid K] [Module 𝕜 K] [AddCommGroup C] [Module 𝕜 C]
    (A : R →ₗ[𝕜] C) (B : K →ₗ[𝕜] C) :
    Function.Surjective (fun p : R × K => (p.1, A p.1 + B p.2)) ↔ Function.Surjective B := by
  constructor
  · intro hT c
    obtain ⟨⟨u, v⟩, huv⟩ := hT (0, c)
    simp only [Prod.mk.injEq] at huv
    obtain ⟨rfl, h⟩ := huv
    exact ⟨v, by simpa using h⟩
  · rintro hB ⟨a, c⟩
    obtain ⟨v, hv⟩ := hB (c - A a)
    exact ⟨(a, v), by simp [hv]⟩

/-- When the cokernel space `C` is zero, every map of the local form is onto: no point is
critical. -/
theorem surjective_localForm_of_subsingleton {𝕜 R K C : Type*} [Semiring 𝕜] [AddCommMonoid R]
    [Module 𝕜 R] [AddCommMonoid K] [Module 𝕜 K] [AddCommGroup C] [Module 𝕜 C]
    [Subsingleton C] (A : R →ₗ[𝕜] C) (B : K →ₗ[𝕜] C) :
    Function.Surjective (fun p : R × K => (p.1, A p.1 + B p.2)) :=
  (surjective_localForm_iff A B).2 fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- The Baire step. In a Baire space `Y` (for example a complete metric space), let `U j`,
`j ∈ ι` with `ι` countable, be open dense sets, and let `O` be a nonempty open set. Then some
point of `O` lies in every `U j`. The countable intersection is dense
(`dense_iInter_of_isOpen`), so it meets the nonempty open set `O`. -/
theorem open_inter_iInter_nonempty {Y ι : Type*} [TopologicalSpace Y] [BaireSpace Y]
    [Countable ι] {U : ι → Set Y} (hUo : ∀ j, IsOpen (U j)) (hUd : ∀ j, Dense (U j))
    {O : Set Y} (hO : IsOpen O) (hO' : O.Nonempty) : (O ∩ ⋂ j, U j).Nonempty :=
  (dense_iInter_of_isOpen hUo hUd).inter_open_nonempty O hO hO'

/-- Countably many maps, each with a countable list `U m j` of open dense sets: the lists are
merged into one list indexed by `ℕ × ℕ`, and a nonempty open set `O` contains a point lying in
every `U m j`. -/
theorem open_inter_iInter_iInter_nonempty {Y : Type*} [TopologicalSpace Y] [BaireSpace Y]
    {U : ℕ → ℕ → Set Y} (hUo : ∀ m j, IsOpen (U m j)) (hUd : ∀ m j, Dense (U m j))
    {O : Set Y} (hO : IsOpen O) (hO' : O.Nonempty) : (O ∩ ⋂ m, ⋂ j, U m j).Nonempty := by
  obtain ⟨y, hyO, hy⟩ := open_inter_iInter_nonempty (U := fun p : ℕ × ℕ => U p.1 p.2)
    (fun p => hUo p.1 p.2) (fun p => hUd p.1 p.2) hO hO'
  exact ⟨y, hyO, Set.mem_iInter₂.2 fun m j => Set.mem_iInter.1 hy (m, j)⟩

/-- Density alone is not enough: the rationals and the irrationals are both dense in `ℝ`, and
they have no common point. Neither set is open, so the Baire step does not apply to them. -/
theorem rat_irrational_dense_disjoint :
    Dense (Set.range ((↑) : ℚ → ℝ)) ∧ Dense {x : ℝ | Irrational x} ∧
      Set.range ((↑) : ℚ → ℝ) ∩ {x : ℝ | Irrational x} = ∅ := by
  refine ⟨Rat.denseRange_cast, dense_irrational, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨q, rfl⟩, hq⟩
  exact hq ⟨q, rfl⟩

end RicciFlow.Analysis.SardSmaleCuspModel
