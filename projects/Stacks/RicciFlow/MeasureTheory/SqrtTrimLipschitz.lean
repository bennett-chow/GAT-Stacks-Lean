/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Lipschitz pieces of a steep function with a jump, and the constants of the BV estimate

Source: Geometric Measure Theory, Chapter 7 §4, "Lipschitz restrictions of a function of
bounded variation", page `geometric-measure-theory/bv-pieces.html`.

**The example (section `#tangent`, figure `#trim-graph`).** Let `u x = 2 √x` for `0 < x < 1`
and `u x = 0` otherwise. For a natural number `N` keep the set
`F N = (-∞, 0] ∪ [1/N², 1 - 1/N] ∪ [1, ∞)`. For `0 < N` we prove:
* `hasDerivAt_u`: on `(0, 1)` the derivative of `u` is `1/√x`;
* `abs_two_sqrt_sub_le`: for `x, y ≥ 1/N²`, `|2√x - 2√y| ≤ N |x - y|`
  (because `√x + √y ≥ 2/N`);
* `abs_u_sub_le`, `lipschitzOnWith_u`: `u` is `2N`-Lipschitz on `F N`;
* `exists_lipschitzWith_extension`: some `2N`-Lipschitz function on all of `ℝ` agrees with `u`
  on `F N` (Mathlib's McShane extension `LipschitzOnWith.extend_real`; the explicit joining by
  segments described on the page is not formalized here);
* `gap_slopes`: the quotients `(2/N)/(1/N²) = 2N` and `2√(1-1/N)/(1/N) = 2N√(1-1/N) ≤ 2N`
  (algebra, valid for every `N > 0`). Read as slopes they need `N ≥ 2`, as on the page: then
  the left segment from `(0, 0)` to `(1/N², 2/N)` has slope `2N`, and the right segment from
  `(1 - 1/N, 2√(1-1/N))` to `(1, 0)` has slope `-2N√(1-1/N)`, whose absolute value is the
  second quotient. For `N = 1` the middle interval `[1, 0]` is empty, `u` vanishes on `F 1`,
  and the secant from `0` to `1` has slope `0` although the first quotient is `2`;
* `F_mono`, `eventually_mem_middle`: the sets increase with `N`, and every `x ∈ (0, 1)` lies
  in the middle interval for all large `N`.
For `2 ≤ N`: `u_gap_ends` gives `u (1/N²) = 2/N` and `u (1 - 1/N) = 2√(1-1/N)`, and
`two_mul_le_of_abs_u_sub_le` shows that `2N` is the best Lipschitz constant on `F N`: the two
retained points `0` and `1/N²` already force it.

**Two moments (paragraph after the boxed item `#result`).** `dist_le_sqrt_mul`: if `f` is
`L₁`-Lipschitz and `g` is `L₂`-Lipschitz on a set, then the planar point `(f, g)` moves at most
`√(L₁² + L₂²)` times the distance.

**Constants of the mean estimate (`#smooth` in `#poincare`, `#telescope`, `#compare`).**
`inv_two_pow_le_one_sub_pow` and `inv_two_pow_le_pow` are the determinant bounds
`(1-t)^k ≥ 2^{-k}` for `t ≤ 1/2` and `t^k ≥ 2^{-k}` for `t ≥ 1/2`;
`two_pow_mul_two_pow` is `C_k = 2^{k+1} 2^k = 2^{2k+1}`;
`sum_half_pow_mul_le`, `tendsto_sum_half_pow_mul` and `abs_sub_le_of_telescope` are the
telescoping step: if consecutive means differ by at most `K 2^{-j} r` and the means converge,
the limit differs from the first mean by at most `2 K r`;
`ball_subset_ball_two_mul` is `B_d(y) ⊂ B_{2d}(x)` when `|x - y| ≤ d`;
`abs_sub_le_A` adds the three bounds of the boxed item `#oscillation` to get
`|u(x) - u(y)| ≤ A_k d (D(x) + D(y))` with `A_k = 3 · 2^{k+1} C_k`, and
`abs_sub_le_two_A_mul` gives the Lipschitz constant `2 A_k N` where `D ≤ N`.
These are the real-number steps of the proof; the Poincaré inequality, Lebesgue points and the
theorem on Lipschitz pieces themselves are not proved here.
Related results not restated here: Ziyang Qin's `DifferentialGeometry` library proves the
general BV Poincaré inequality (`bv_poincare_inequality` in `BoundedVariation/Compactness.lean`),
and the the related development (`segment-poincare-constants`) proves the half-split constant
`(ℓ/s)^{n-1} ≤ 2^{n-1}` on the far half `0 < s ≤ ℓ ≤ 2s`, for another page.

**The indicator of `(0, 1)` (fold-out `#indicator` in `#compare`).** For
`μ = δ₀ + δ₁` let `maxRatio μ x = sup_{r > 0} μ(B_r(x)) / |B_r(x)|`.
`ofReal_le_maxRatio`: for `x ≠ 0`, `maxRatio μ x ≥ 1/(2|x|)`; `le_abs_of_maxRatio_le`: so
`maxRatio μ x ≤ N` forces `|x| ≥ 1/(2N)`. `one_div_le_sub_of_indicator`: if the indicator
satisfies an `L`-Lipschitz bound at `x < 0 < y < 1`, then `y - x ≥ 1/L`. That `δ₀ + δ₁` is the
variation measure of the indicator is not proved here.

**Widget (`#trim-graph`).** `widget_three`: for `N = 3` the left gap is `1/9`, the right gap
is `1/3`, the bound is `6`, and the slope `1/√x` at `x = 1/9` is `3`.
-/

open Filter Topology
open scoped NNReal ENNReal

namespace RicciFlow.MeasureTheory.SqrtTrimLipschitz

open _root_.MeasureTheory

/-- The height moment of the page: `u x = 2 √x` for `0 < x < 1` and `u x = 0` elsewhere
(including at `x = 1`). It has a vertical tangent at `0` and a jump of size `2` at `1`. -/
noncomputable def u (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then 2 * √x else 0

/-- The retained set `F N = (-∞, 0] ∪ [1/N², 1 - 1/N] ∪ [1, ∞)`. It omits the steep start
`(0, 1/N²)` and the approach `(1 - 1/N, 1)` to the jump. -/
def F (N : ℕ) : Set ℝ := Set.Iic 0 ∪ Set.Icc (1 / (N : ℝ) ^ 2) (1 - 1 / (N : ℝ)) ∪ Set.Ici 1

/-- The constant `C_k = 2^{2k+1}` of the normalized mean estimate on a ball in `ℝ^k`. -/
def C (k : ℕ) : ℝ := 2 ^ (2 * k + 1)

/-- The constant `A_k = 3 · 2^{k+1} C_k` of the pointwise estimate in the boxed item
`#oscillation`. -/
def A (k : ℕ) : ℝ := 3 * 2 ^ (k + 1) * C k

/-- The maximal ratio `D(x) = sup_{r > 0} μ(B_r(x)) / |B_r(x)|` of a measure `μ` to the volume on
open balls centered at `x`, as an extended nonnegative real. -/
noncomputable def maxRatio {X : Type*} [PseudoMetricSpace X] [MeasureSpace X] (μ : Measure X)
    (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), μ (Metric.ball x r) / volume (Metric.ball x r)

/-- `u` vanishes on `(-∞, 0]`. -/
private lemma u_of_le_zero {x : ℝ} (hx : x ≤ 0) : u x = 0 := by
  simp only [u]
  split_ifs with h
  · linarith [h.1]
  · rfl

/-- `u` vanishes on `[1, ∞)`. -/
private lemma u_of_one_le {x : ℝ} (hx : 1 ≤ x) : u x = 0 := by
  simp only [u]
  split_ifs with h
  · linarith [h.2]
  · rfl

/-- `u x = 2 √x` on `(0, 1)`. -/
private lemma u_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : u x = 2 * √x := by
  simp only [u]
  split_ifs with h
  · rfl
  · exact absurd ⟨hx.1, hx.2⟩ h

/-- For `z ≥ 1/N²`, `√z ≥ 1/N`. -/
private lemma one_div_le_sqrt {N : ℕ} {z : ℝ} (hz : z ∈ Set.Ici (1 / (N : ℝ) ^ 2)) :
    1 / (N : ℝ) ≤ √z := by
  have := Real.sqrt_le_sqrt (Set.mem_Ici.mp hz)
  rwa [← one_div_pow, Real.sqrt_sq (by positivity)] at this

/-- On `(0, 1)` the function `u` agrees with `2 √x` near `x`, so its derivative is `1/√x`. -/
theorem hasDerivAt_u {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : HasDerivAt u (1 / √x) x := by
  have hs : √x ≠ 0 := Real.sqrt_ne_zero'.mpr hx.1
  have hd : HasDerivAt (fun y => 2 * √y) (1 / √x) x := by
    have h := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hx.1.ne')
    rwa [show 2 * (1 / (2 * √x)) = 1 / √x by field_simp] at h
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact u_of_mem_Ioo hy

/-- For `x, y ≥ 1/N²` with `0 < N`, `|2√x - 2√y| ≤ N |x - y|`. Indeed
`2√x - 2√y = 2 (x - y)/(√x + √y)` and `√x + √y ≥ 2/N`. -/
theorem abs_two_sqrt_sub_le {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ Set.Ici (1 / (N : ℝ) ^ 2), ∀ y ∈ Set.Ici (1 / (N : ℝ) ^ 2),
      |2 * √x - 2 * √y| ≤ N * |x - y| := by
  intro x hx y hy
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 ≤ x := le_trans (by positivity) (Set.mem_Ici.mp hx)
  have hy0 : 0 ≤ y := le_trans (by positivity) (Set.mem_Ici.mp hy)
  have h1 : 1 ≤ N * √x := (div_le_iff₀' hN').mp (one_div_le_sqrt hx)
  have h2 : 1 ≤ N * √y := (div_le_iff₀' hN').mp (one_div_le_sqrt hy)
  have hs : 2 ≤ N * (√x + √y) := by linarith
  have e : x - y = (√x - √y) * (√x + √y) := by
    have e1 := Real.sq_sqrt hx0
    have e2 := Real.sq_sqrt hy0
    linear_combination -e1 + e2
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √x + √y),
    show 2 * √x - 2 * √y = 2 * (√x - √y) by ring, abs_mul, abs_two]
  calc 2 * |√x - √y| = |√x - √y| * 2 := by ring
    _ ≤ |√x - √y| * (N * (√x + √y)) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = N * (|√x - √y| * (√x + √y)) := by ring

/-- For `0 < N`, `u` is `2N`-Lipschitz on `F N`. Two middle points use `abs_two_sqrt_sub_le`.
A left point `x ≤ 0` and a middle point `y` use `2√y ≤ 2N y` (from `y ≥ 1/N²`). A middle
point `y` and a right point `x ≥ 1` use `x - y ≥ 1/N`, so `2N (x - y) ≥ 2 ≥ 2√y`. On the two
outer pieces `u = 0`. -/
theorem abs_u_sub_le {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ F N, ∀ y ∈ F N, |u x - u y| ≤ 2 * N * |x - y| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmid : ∀ {z : ℝ}, z ∈ Set.Icc (1 / (N : ℝ) ^ 2) (1 - 1 / (N : ℝ)) →
      u z = 2 * √z ∧ z ∈ Set.Ici (1 / (N : ℝ) ^ 2) ∧ 0 < z ∧ z < 1 := by
    intro z hz
    have h0 : 0 < z := lt_of_lt_of_le (one_div_pos.mpr (pow_pos hN' 2)) hz.1
    have h1 : z < 1 := by linarith [hz.2, one_div_pos.mpr hN']
    exact ⟨u_of_mem_Ioo ⟨h0, h1⟩, hz.1, h0, h1⟩
  have lm : ∀ {x y : ℝ}, x ≤ 0 → y ∈ Set.Icc (1 / (N : ℝ) ^ 2) (1 - 1 / (N : ℝ)) →
      |u x - u y| ≤ 2 * N * |x - y| := by
    intro x y hx hy
    obtain ⟨hu, hy1, hy0, -⟩ := hmid hy
    have h1 : 1 ≤ N * √y := (div_le_iff₀' hN').mp (one_div_le_sqrt hy1)
    have h2 : 1 * √y ≤ N * √y * √y := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg y)
    have h3 : N * √y * √y = N * y := by rw [mul_assoc, Real.mul_self_sqrt hy0.le]
    have h4 : 0 ≤ (N : ℝ) * -x := mul_nonneg hN'.le (neg_nonneg.mpr hx)
    rw [u_of_le_zero hx, hu, zero_sub, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith
  have mr : ∀ {x y : ℝ}, 1 ≤ x → y ∈ Set.Icc (1 / (N : ℝ) ^ 2) (1 - 1 / (N : ℝ)) →
      |u x - u y| ≤ 2 * N * |x - y| := by
    intro x y hx hy
    obtain ⟨hu, -, hy0, hy1⟩ := hmid hy
    have h1 : √y ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hy1.le
    have h2 : (N : ℝ) * (1 / N) ≤ N * (x - y) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.2]) hN'.le
    rw [mul_one_div_cancel hN'.ne'] at h2
    rw [u_of_one_le hx, hu, zero_sub, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith
  intro x hx y hy
  simp only [F, Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hx hy
  have hz : 0 ≤ 2 * (N : ℝ) * |x - y| := by positivity
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · rw [u_of_le_zero hx, u_of_le_zero hy, sub_self, abs_zero]; exact hz
  · exact lm hx hy
  · rw [u_of_le_zero hx, u_of_one_le hy, sub_self, abs_zero]; exact hz
  · rw [abs_sub_comm, abs_sub_comm x]; exact lm hy hx
  · have h := abs_two_sqrt_sub_le hN x (hmid hx).2.1 y (hmid hy).2.1
    rw [(hmid hx).1, (hmid hy).1]
    have := mul_nonneg hN'.le (abs_nonneg (x - y))
    linarith
  · rw [abs_sub_comm, abs_sub_comm x]; exact mr hy hx
  · rw [u_of_one_le hx, u_of_le_zero hy, sub_self, abs_zero]; exact hz
  · exact mr hx hy
  · rw [u_of_one_le hx, u_of_one_le hy, sub_self, abs_zero]; exact hz

/-- `abs_u_sub_le` in Mathlib's form: `u` is `2N`-Lipschitz on `F N` for `0 < N`. -/
theorem lipschitzOnWith_u {N : ℕ} (hN : 0 < N) : LipschitzOnWith (2 * (N : ℝ≥0)) u (F N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  exact abs_u_sub_le hN x hx y hy

/-- For `0 < N` there is a `2N`-Lipschitz function on `ℝ` that agrees with `u` on `F N`
(Mathlib's `LipschitzOnWith.extend_real`). -/
theorem exists_lipschitzWith_extension {N : ℕ} (hN : 0 < N) :
    ∃ g : ℝ → ℝ, LipschitzWith (2 * (N : ℝ≥0)) g ∧ Set.EqOn u g (F N) := by
  exact (lipschitzOnWith_u hN).extend_real

/-- For `2 ≤ N` the endpoint values across the two gaps: `u (1/N²) = 2/N` and
`u (1 - 1/N) = 2 √(1 - 1/N)`. -/
theorem u_gap_ends {N : ℕ} (hN : 2 ≤ N) :
    u (1 / (N : ℝ) ^ 2) = 2 / N ∧ u (1 - 1 / (N : ℝ)) = 2 * √(1 - 1 / (N : ℝ)) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  have hq : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have hp : 0 < 1 / (N : ℝ) := one_div_pos.mpr hN'
  have hsq : 1 / (N : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hN' 2)]
    nlinarith
  refine ⟨?_, u_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  rw [u_of_mem_Ioo ⟨one_div_pos.mpr (pow_pos hN' 2), hsq⟩, ← one_div_pow,
    Real.sqrt_sq hp.le, mul_one_div]

/-- The quotients behind the slopes of the segments joining the ends across the gaps, as
algebra valid for every `0 < N`: `(2/N)/(1/N²) = 2N` and `2√(1 - 1/N)/(1/N) = 2N√(1 - 1/N)`,
which is at most `2N`. As slopes they need `N ≥ 2` (the page's setting): the left segment has
slope `2N`, and the right segment, from `(1 - 1/N, 2√(1 - 1/N))` down to `(1, 0)`, has slope
`-2N√(1 - 1/N)`, so the second quotient is its absolute value. For `N = 1` the middle interval
is empty, `u` vanishes on `F 1` and the secant from `0` to `1` has slope `0`. -/
theorem gap_slopes {N : ℕ} (hN : 0 < N) :
    (2 / (N : ℝ)) / (1 / (N : ℝ) ^ 2) = 2 * N ∧
      2 * √(1 - 1 / (N : ℝ)) / (1 / (N : ℝ)) = 2 * N * √(1 - 1 / (N : ℝ)) ∧
      2 * N * √(1 - 1 / (N : ℝ)) ≤ 2 * N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [div_div_eq_mul_div, div_one, pow_two, ← mul_assoc, div_mul_cancel₀ _ hN']
  · rw [div_div_eq_mul_div, div_one]
    ring
  · have h : √(1 - 1 / (N : ℝ)) ≤ 1 := by
      have := Real.sqrt_le_sqrt (show 1 - 1 / (N : ℝ) ≤ 1 by
        linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)])
      rwa [Real.sqrt_one] at this
    exact mul_le_of_le_one_right (by positivity) h

/-- Sharpness for `2 ≤ N`: any `L` with `|u x - u y| ≤ L |x - y|` on `F N` satisfies
`2N ≤ L`, since the retained points `0` and `1/N²` give `|u (1/N²) - u 0| = 2/N`. -/
theorem two_mul_le_of_abs_u_sub_le {N : ℕ} (hN : 2 ≤ N) {L : ℝ}
    (hL : ∀ x ∈ F N, ∀ y ∈ F N, |u x - u y| ≤ L * |x - y|) : 2 * N ≤ L := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  have hq : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have hp : 0 < 1 / (N : ℝ) := one_div_pos.mpr hN'
  have hmem : 1 / (N : ℝ) ^ 2 ∈ F N := by
    refine Or.inl (Or.inr ⟨le_rfl, ?_⟩)
    rw [← one_div_pow]
    nlinarith
  have h0 : (0 : ℝ) ∈ F N := Or.inl (Or.inl (Set.mem_Iic.mpr le_rfl))
  have h := hL _ hmem 0 h0
  rw [(u_gap_ends hN).1, u_of_le_zero le_rfl, sub_zero, sub_zero, abs_of_pos (div_pos two_pos hN'),
    abs_of_pos (one_div_pos.mpr (pow_pos hN' 2)), mul_one_div,
    div_le_div_iff₀ hN' (pow_pos hN' 2)] at h
  exact le_of_mul_le_mul_left (by linarith) hN'

/-- The retained sets increase: `F N ⊆ F M` for `0 < N ≤ M`. -/
theorem F_mono {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) : F N ⊆ F M := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have h1 : 1 / (M : ℝ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hN' 2) (by gcongr)
  have h2 : 1 / (M : ℝ) ≤ 1 / N := one_div_le_one_div_of_le hN' hNM'
  intro x hx
  simp only [F, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr ⟨h1.trans hx.1, hx.2.trans (by linarith)⟩)
  · exact Or.inr hx

/-- Every `x ∈ (0, 1)` lies in the middle interval `[1/N², 1 - 1/N]` for all large `N`. -/
theorem eventually_mem_middle :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ N : ℕ in atTop, x ∈ Set.Icc (1 / (N : ℝ) ^ 2) (1 - 1 / (N : ℝ)) := by
  intro x hx
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < 1 - x :=
    h0.eventually_lt_const (by linarith [hx.2])
  have h2 : ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) ^ 2 < x := by
    have := h0.pow 2
    rw [zero_pow two_ne_zero] at this
    exact this.eventually_lt_const hx.1
  filter_upwards [h1, h2] with N hN1 hN2
  simp only [one_div_pow] at hN2
  exact ⟨hN2.le, by linarith⟩

/-- Two moments: if `f` is `L₁`-Lipschitz and `g` is `L₂`-Lipschitz on `s`, then
`√((f x - f y)² + (g x - g y)²) ≤ √(L₁² + L₂²) · dist x y` for `x, y ∈ s`. -/
theorem dist_le_sqrt_mul {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} {L₁ L₂ : ℝ≥0}
    {s : Set X} (hf : LipschitzOnWith L₁ f s) (hg : LipschitzOnWith L₂ g s) :
    ∀ x ∈ s, ∀ y ∈ s,
      √((f x - f y) ^ 2 + (g x - g y) ^ 2) ≤ √((L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2) * dist x y := by
  intro x hx y hy
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2
  have ha : (f x - f y) ^ 2 ≤ ((L₁ : ℝ) * dist x y) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hb : (g x - g y) ^ 2 ≤ ((L₂ : ℝ) * dist x y) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc √((f x - f y) ^ 2 + (g x - g y) ^ 2)
      ≤ √(((L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2) * dist x y ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc (f x - f y) ^ 2 + (g x - g y) ^ 2
            ≤ ((L₁ : ℝ) * dist x y) ^ 2 + ((L₂ : ℝ) * dist x y) ^ 2 := add_le_add ha hb
          _ = ((L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2) * dist x y ^ 2 := by ring
    _ = √((L₁ : ℝ) ^ 2 + (L₂ : ℝ) ^ 2) * dist x y := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]

/-- The determinant bound for `t ≤ 1/2`: `2^{-k} ≤ (1 - t)^k`. -/
theorem inv_two_pow_le_one_sub_pow (k : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) :
    (2 : ℝ)⁻¹ ^ k ≤ (1 - t) ^ k := by
  exact pow_le_pow_left₀ (by norm_num)
    (by rw [show (2 : ℝ)⁻¹ = 1 - 1 / 2 by norm_num]; linarith) k

/-- The determinant bound for `t ≥ 1/2`: `2^{-k} ≤ t^k`. -/
theorem inv_two_pow_le_pow (k : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) : (2 : ℝ)⁻¹ ^ k ≤ t ^ k := by
  exact pow_le_pow_left₀ (by norm_num) (by rwa [← one_div]) k

/-- `C_k = 2^{k+1} · 2^k`. -/
theorem two_pow_mul_two_pow (k : ℕ) : (2 : ℝ) ^ (k + 1) * 2 ^ k = C k := by
  rw [C, ← pow_add]
  congr 1
  omega

/-- For `r ≥ 0` the partial sums of `∑ 2^{-j} r` are at most `2r`. -/
theorem sum_half_pow_mul_le {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j * r) ≤ 2 * r := by
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le m) hr

/-- The partial sums of `∑ 2^{-j} r` tend to `2r`. -/
theorem tendsto_sum_half_pow_mul (r : ℝ) :
    Tendsto (fun m => ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j * r) atTop (𝓝 (2 * r)) := by
  exact (hasSum_geometric_two.mul_right r).tendsto_sum_nat

/-- The telescoping step: if consecutive terms satisfy `|a (j+1) - a j| ≤ K 2^{-j} r` and
`a j → ℓ`, then `|ℓ - a 0| ≤ 2 K r`. No sign hypothesis is needed: the case `j = 0` forces
`K r ≥ 0`. -/
theorem abs_sub_le_of_telescope {a : ℕ → ℝ} {ℓ K r : ℝ}
    (h : ∀ j, |a (j + 1) - a j| ≤ K * ((1 / 2) ^ j * r)) (ha : Tendsto a atTop (𝓝 ℓ)) :
    |ℓ - a 0| ≤ 2 * K * r := by
  have hKr : 0 ≤ K * r := by
    have := (abs_nonneg _).trans (h 0)
    rwa [pow_zero, one_mul] at this
  have hm : ∀ m, |a m - a 0| ≤ 2 * K * r := fun m => by
    rw [← Finset.sum_range_sub a m]
    calc |∑ i ∈ Finset.range m, (a (i + 1) - a i)|
        ≤ ∑ i ∈ Finset.range m, |a (i + 1) - a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i * (K * r) :=
          Finset.sum_le_sum fun i _ => (h i).trans_eq (by ring)
      _ ≤ 2 * (K * r) := sum_half_pow_mul_le hKr m
      _ = 2 * K * r := by ring
  exact le_of_tendsto' (ha.sub_const (a 0)).abs hm

/-- `B_d(y) ⊆ B_{2d}(x)` when `dist y x ≤ d`. -/
theorem ball_subset_ball_two_mul {X : Type*} [PseudoMetricSpace X] {x y : X} {d : ℝ}
    (h : dist y x ≤ d) : Metric.ball y d ⊆ Metric.ball x (2 * d) := by
  exact Metric.ball_subset_ball' (by linarith)

/-- Adding the three bounds of the boxed item `#oscillation`: if
`|u_x - m_x| ≤ 2^{k+1} C_k (2d) D_x` (center estimate at radius `2d` about `x`),
`|m_y - m_x| ≤ 2^k C_k (2d) D_x` (the two balls) and `|u_y - m_y| ≤ 2^{k+1} C_k d D_y`
(center estimate at radius `d` about `y`), with `d, D_y ≥ 0`, then
`|u_x - u_y| ≤ 2^{k+1} C_k d (3 D_x + D_y) ≤ A_k d (D_x + D_y)`. -/
theorem abs_sub_le_A {k : ℕ} {ux uy mx my d Dx Dy : ℝ} (hd : 0 ≤ d) (hDy : 0 ≤ Dy)
    (h₁ : |ux - mx| ≤ 2 ^ (k + 1) * C k * (2 * d) * Dx)
    (h₂ : |my - mx| ≤ 2 ^ k * C k * (2 * d) * Dx)
    (h₃ : |uy - my| ≤ 2 ^ (k + 1) * C k * d * Dy) :
    |ux - uy| ≤ A k * d * (Dx + Dy) := by
  have hC : 0 ≤ C k := by unfold C; positivity
  have hP : (0 : ℝ) ≤ 2 ^ k := by positivity
  have h4 : 0 ≤ 2 ^ k * C k * d * Dy := mul_nonneg (mul_nonneg (mul_nonneg hP hC) hd) hDy
  have e : 2 ^ (k + 1) * C k * (2 * d) * Dx + 2 ^ k * C k * (2 * d) * Dx +
      2 ^ (k + 1) * C k * d * Dy ≤ A k * d * (Dx + Dy) := by
    simp only [A, pow_succ]
    nlinarith [h4]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- Where also `D_x ≤ N` and `D_y ≤ N`, the bound of `abs_sub_le_A` gives the Lipschitz bound
`|u_x - u_y| ≤ 2 A_k N d`. -/
theorem abs_sub_le_two_A_mul {k : ℕ} {ux uy mx my d Dx Dy N : ℝ} (hd : 0 ≤ d) (hDy : 0 ≤ Dy)
    (hDxN : Dx ≤ N) (hDyN : Dy ≤ N)
    (h₁ : |ux - mx| ≤ 2 ^ (k + 1) * C k * (2 * d) * Dx)
    (h₂ : |my - mx| ≤ 2 ^ k * C k * (2 * d) * Dx)
    (h₃ : |uy - my| ≤ 2 ^ (k + 1) * C k * d * Dy) :
    |ux - uy| ≤ 2 * A k * N * d := by
  have hA : 0 ≤ A k * d := mul_nonneg (by unfold A C; positivity) hd
  calc |ux - uy| ≤ A k * d * (Dx + Dy) := abs_sub_le_A hd hDy h₁ h₂ h₃
    _ ≤ A k * d * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hA
    _ = 2 * A k * N * d := by ring

/-- For `μ = δ₀ + δ₁` on `ℝ` and `|x| < r`, the ball `B_r(x)` contains `0`, so
`1 ≤ μ (B_r(x))`. -/
theorem one_le_diracPair_ball {x r : ℝ} (h : |x| < r) :
    1 ≤ (Measure.dirac (0 : ℝ) + Measure.dirac 1 : Measure ℝ) (Metric.ball x r) := by
  have h0 : (0 : ℝ) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg]
    exact h
  rw [Measure.add_apply, Measure.dirac_apply_of_mem h0]
  exact le_add_of_le_of_nonneg le_rfl (by positivity)

/-- For `μ = δ₀ + δ₁` on `ℝ` and `x ≠ 0`, `maxRatio μ x ≥ 1/(2|x|)`: every radius `r > |x|`
gives the ratio at least `1/(2r)`, and `1/(2r) → 1/(2|x|)` as `r ↓ |x|`. -/
theorem ofReal_le_maxRatio {x : ℝ} (hx : x ≠ 0) :
    ENNReal.ofReal (1 / (2 * |x|)) ≤ maxRatio (Measure.dirac (0 : ℝ) + Measure.dirac 1) x := by
  have hx' : 0 < |x| := abs_pos.mpr hx
  have key : ∀ r, |x| < r →
      ENNReal.ofReal (1 / (2 * r)) ≤ maxRatio (Measure.dirac (0 : ℝ) + Measure.dirac 1) x := by
    intro r hr
    have hr0 : 0 < r := hx'.trans hr
    have h1 := one_le_diracPair_ball hr
    unfold maxRatio
    refine le_trans ?_ (le_iSup₂_of_le r hr0 le_rfl)
    rw [Real.volume_ball, ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one]
    gcongr
  have hc : ContinuousAt (fun r : ℝ => 1 / (2 * r)) |x| :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx))
  have ht := ENNReal.tendsto_ofReal (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi |x|)))
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using key r hr

/-- For `μ = δ₀ + δ₁` and `x ≠ 0`, `maxRatio μ x ≤ N` forces `|x| ≥ 1/(2N)`. -/
theorem le_abs_of_maxRatio_le {x : ℝ} {N : ℕ} (hx : x ≠ 0)
    (hD : maxRatio (Measure.dirac (0 : ℝ) + Measure.dirac 1) x ≤ N) :
    1 / (2 * (N : ℝ)) ≤ |x| := by
  have hx' : 0 < |x| := abs_pos.mpr hx
  have h := (ofReal_le_maxRatio hx).trans hD
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg N)] at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ (mul_pos two_pos hx')] at h
    rw [div_le_iff₀ (mul_pos two_pos hN')]
    linarith

/-- For the indicator of `(0, 1)`, an `L`-Lipschitz bound with `L > 0` at points
`x < 0 < y < 1` forces `y - x ≥ 1/L`, since the values differ by one. -/
theorem one_div_le_sub_of_indicator {L x y : ℝ} (hL : 0 < L) (hx : x < 0) (hy : 0 < y)
    (hy1 : y < 1)
    (h : |(Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y -
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x| ≤ L * |y - x|) :
    1 / L ≤ y - x := by
  have hmy : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy, hy1⟩
  have hmx : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => by linarith [h.1]
  simp only [Set.indicator_of_mem hmy, Set.indicator_of_notMem hmx, sub_zero, abs_one] at h
  rw [abs_of_pos (by linarith : 0 < y - x)] at h
  rw [div_le_iff₀ hL]
  linarith

/-- The widget for `N = 3`: left gap `1/9`, right gap `1/3`, bound `6`, and slope `1/√x = 3`
where the middle arc starts, at `x = 1/9`. -/
theorem widget_three :
    1 / (3 : ℝ) ^ 2 - 0 = 1 / 9 ∧ 1 - (1 - 1 / (3 : ℝ)) = 1 / 3 ∧ 2 * (3 : ℝ) = 6 ∧
      1 / √(1 / (3 : ℝ) ^ 2) = 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show (1 : ℝ) / 3 ^ 2 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end RicciFlow.MeasureTheory.SqrtTrimLipschitz
