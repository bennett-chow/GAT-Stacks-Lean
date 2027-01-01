/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A lacunary cosine series with divergent second differences

Source: Differential Geometry Stacks Project, `foundations/heat-kernel-estimate/two-examples.html`,
the pulses example (`#pulses`). There the changing-source counterexample uses a profile
`B ∑ a_j 4^{-j} cos(2^j x)` with `a_j → 0` but `∑ a_j = ∞`. This file proves the one-variable
facts it needs.

Let `a_j` be real coefficients with `|a_j| ≤ M` and put
`F_a(x) = ∑_{j ≥ 0} a_j 4^{-j} cos(2^j x)` (`lacunaryCos`).

* `F_a` is differentiable, with `F_a'(x) = -∑ a_j 2^{-j} sin(2^j x)` (`hasDerivAt_lacunaryCos`);
  hence continuous, and `|F_a(x) - F_a(y)| ≤ 2M|x - y|` (`abs_lacunaryCos_sub_le`).
* The second difference quotient at `0` is a weighted sum of the coefficients:
  for `h ≠ 0`, `(2F_a(0) - F_a(h) - F_a(-h))/h² = ∑ a_j q(2^j h)` with
  `q(z) = 2(1 - cos z)/z² ∈ [0, 1]` and `q(z) → 1` as `z → 0` (`hasSum_secondDifference`).
* If `0 ≤ a_j ≤ M` and `∑ a_j = ∞`, the quotient tends to `+∞` as `h → 0`, `h ≠ 0` (the full
  punctured neighbourhood; `tendsto_secondDifference_atTop`). A second derivative at `0` would
  give a finite limit by Taylor expansion, so `F_a` is Lipschitz but not twice differentiable
  at `0`; that last implication is a written step.
* If `a` is summable, the quotient tends to `∑ a_j` (`tendsto_secondDifference_of_summable`).
  For real coefficients, Lean's `Summable` here is absolute summability. So for bounded
  **nonnegative** coefficients the dichotomy is exact: blow-up if and only if `∑ a_j = ∞`. For
  signed coefficients, failure of absolute summability alone does not force blow-up: for
  `a_j = (-1)^j/(j + 1)` the quotient tends to `log 2` (Codex's review of #395; a written
  argument from `q(2z) = q(z)(1 + cos z)/2`, not formalized here).
* For the page's pulses (`#pulses`), take `a_0 = 0` to match the page's indexing and multiply
  by the positive pulse factor `B`. The heat representation is a written step.
* Modulus comparison without concavity: if `ω` is monotone and subadditive on `[0, ∞)`,
  then `ω(L) min(1, h/L) ≤ 2ω(h)` for `h, L > 0` (`modulus_mul_min_le`).
-/

namespace RicciFlow.Analysis.LacunarySecondDifference

open Filter Topology

/-- The lacunary cosine series `F_a(x) = ∑_{j ≥ 0} a_j 4^{-j} cos(2^j x)`.

The frequencies `2^j` double at each step, and the geometric factor `4^{-j}` falls by `4`
(the full amplitudes `a_j 4^{-j}` also include the variable `a_j`).
When `|a_j| ≤ M` the series converges absolutely, since its terms are at most `M 4^{-j}`
(`summable_lacunaryTerm`); without such a bound the Lean `tsum` may be the junk value `0`. -/
noncomputable def lacunaryCos (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, a j * (1 / 4) ^ j * Real.cos (2 ^ j * x)

/-- The normalized second difference of `cos` at `0`: `q(z) = 2(1 - cos z)/z²`.
It satisfies `0 ≤ q z ≤ 1` (`cosRatio_nonneg`, `cosRatio_le_one`) and `q z → 1` as `z → 0`
(`abs_cosRatio_sub_one_le`). In Lean `q 0 = 0`; only `z ≠ 0` is ever used. -/
noncomputable def cosRatio (z : ℝ) : ℝ :=
  2 * (1 - Real.cos z) / z ^ 2

/-- The terms of the series are summable when `|a_j| ≤ M`: each is at most `M 4^{-j}`. -/
theorem summable_lacunaryTerm {a : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |a j| ≤ M) (x : ℝ) :
    Summable fun j : ℕ => a j * (1 / 4) ^ j * Real.cos (2 ^ j * x) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left M)
    fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ j)]
  have h1 := Real.abs_cos_le_one (2 ^ j * x)
  have h2 : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
  calc |a j| * (1 / 4) ^ j * |Real.cos (2 ^ j * x)| ≤ |a j| * (1 / 4) ^ j :=
        mul_le_of_le_one_right (by positivity) h1
    _ ≤ M * (1 / 4) ^ j := mul_le_mul_of_nonneg_right (hM j) h2

/-- **First derivative.** If `|a_j| ≤ M`, then `F_a` is differentiable everywhere and its
derivative is the termwise derivative `F_a'(x) = -∑ a_j 2^{-j} sin(2^j x)`, since
`d/dx [4^{-j} cos(2^j x)] = -2^{-j} sin(2^j x)`. The bound `|a_j| ≤ M` gives the summable
majorant `M 2^{-j}` needed for termwise differentiation (`hasDerivAt_tsum`). -/
theorem hasDerivAt_lacunaryCos {a : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |a j| ≤ M) (x : ℝ) :
    HasDerivAt (lacunaryCos a) (-∑' j : ℕ, a j * (1 / 2) ^ j * Real.sin (2 ^ j * x)) x := by
  have hd : ∀ (j : ℕ) (y : ℝ), HasDerivAt (fun z => a j * (1 / 4) ^ j * Real.cos (2 ^ j * z))
      (-(a j * (1 / 2) ^ j * Real.sin (2 ^ j * y))) y := by
    intro j y
    have h := (((hasDerivAt_id y).const_mul (2 ^ j : ℝ)).cos).const_mul (a j * (1 / 4) ^ j)
    simp only [id] at h
    convert h using 1
    have e : ((1 : ℝ) / 2) ^ j = (1 / 4) ^ j * 2 ^ j := by
      rw [← mul_pow]; norm_num
    rw [e]; ring
  have hb : ∀ (j : ℕ) (y : ℝ), ‖-(a j * (1 / 2) ^ j * Real.sin (2 ^ j * y))‖ ≤ M * (1 / 2) ^ j := by
    intro j y
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j)]
    have h1 := Real.abs_sin_le_one (2 ^ j * y)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    calc |a j| * (1 / 2) ^ j * |Real.sin (2 ^ j * y)| ≤ |a j| * (1 / 2) ^ j :=
          mul_le_of_le_one_right (by positivity) h1
      _ ≤ M * (1 / 2) ^ j := mul_le_mul_of_nonneg_right (hM j) h2
  have := hasDerivAt_tsum (summable_geometric_two.mul_left M) hd hb
    (summable_lacunaryTerm hM 0) x
  rw [tsum_neg] at this
  exact this

/-- **Continuity.** `F_a` is continuous when `|a_j| ≤ M`, being differentiable. -/
theorem continuous_lacunaryCos {a : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |a j| ≤ M) :
    Continuous (lacunaryCos a) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_lacunaryCos hM x).continuousAt

/-- **Lipschitz bound.** If `|a_j| ≤ M`, then `|F_a x - F_a y| ≤ 2M |x - y|`.
The derivative is at most `∑ M 2^{-j} = 2M` in absolute value, and the mean value
theorem converts this into the first-difference bound. -/
theorem abs_lacunaryCos_sub_le {a : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |a j| ≤ M) (x y : ℝ) :
    |lacunaryCos a x - lacunaryCos a y| ≤ 2 * M * |x - y| := by
  have hb : ∀ z ∈ (Set.univ : Set ℝ),
      ‖-∑' j : ℕ, a j * (1 / 2) ^ j * Real.sin (2 ^ j * z)‖ ≤ 2 * M := by
    intro z _
    rw [norm_neg]
    have hs : HasSum (fun j : ℕ => M * (1 / 2) ^ j) (M * 2) := hasSum_geometric_two.mul_left M
    rw [mul_comm 2 M]
    refine tsum_of_norm_bounded hs fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j)]
    have h1 := Real.abs_sin_le_one (2 ^ j * z)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    calc |a j| * (1 / 2) ^ j * |Real.sin (2 ^ j * z)| ≤ |a j| * (1 / 2) ^ j :=
          mul_le_of_le_one_right (by positivity) h1
      _ ≤ M * (1 / 2) ^ j := mul_le_mul_of_nonneg_right (hM j) h2
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_lacunaryCos hM z).hasDerivWithinAt) hb convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using this

/-- `q z ≥ 0`, because `cos z ≤ 1`. -/
theorem cosRatio_nonneg (z : ℝ) : 0 ≤ cosRatio z := by
  unfold cosRatio
  have := Real.cos_le_one z
  have : 0 ≤ 2 * (1 - Real.cos z) := by linarith
  positivity

/-- `q z ≤ 1`, because `1 - z²/2 ≤ cos z` (`Real.one_sub_sq_div_two_le_cos`). -/
theorem cosRatio_le_one (z : ℝ) : cosRatio z ≤ 1 := by
  unfold cosRatio
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num
  rw [div_le_one (by positivity)]
  have := Real.one_sub_sq_div_two_le_cos (x := z)
  linarith

/-- For `0 < |z| ≤ 1`, `|q z - 1| ≤ z²/4`. From the Taylor bound
`|cos z - (1 - z²/2)| ≤ (5/96)|z|⁴` (`Real.cos_bound`) one gets
`|q z - 1| = 2|cos z - (1 - z²/2)|/z² ≤ (5/48) z² ≤ z²/4`. -/
theorem abs_cosRatio_sub_one_le {z : ℝ} (hz0 : z ≠ 0) (hz : |z| ≤ 1) :
    |cosRatio z - 1| ≤ z ^ 2 / 4 := by
  have hb := Real.cos_bound hz
  have hz2 : 0 < z ^ 2 := by positivity
  have e : cosRatio z - 1 = -2 * (Real.cos z - (1 - z ^ 2 / 2)) / z ^ 2 := by
    unfold cosRatio; field_simp; ring
  rw [e, abs_div, abs_of_pos hz2, div_le_iff₀ hz2, abs_mul]
  have h4 : |z| ^ 4 = z ^ 2 * z ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, sq]
  rw [h4] at hb
  norm_num
  nlinarith

/-- **Second-difference identity.** For `h ≠ 0` and `|a_j| ≤ M`,
`(2F_a(0) - F_a(h) - F_a(-h))/h² = ∑ a_j q(2^j h)` (as a convergent sum).
Indeed `2 - 2cos(2^j h)` multiplies `a_j 4^{-j}`, and `4^{-j}/h² = 1/(2^j h)²`. -/
theorem hasSum_secondDifference {a : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |a j| ≤ M) {h : ℝ}
    (hh : h ≠ 0) :
    HasSum (fun j : ℕ => a j * cosRatio (2 ^ j * h))
      ((2 * lacunaryCos a 0 - lacunaryCos a h - lacunaryCos a (-h)) / h ^ 2) := by
  have H := ((((summable_lacunaryTerm hM 0).hasSum.mul_left 2).sub
    (summable_lacunaryTerm hM h).hasSum).sub (summable_lacunaryTerm hM (-h)).hasSum).div_const
    (h ^ 2)
  convert H using 1
  · funext j
    have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have e : ((1 : ℝ) / 4) ^ j = 1 / ((2 : ℝ) ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, one_div, one_div, inv_pow]; norm_num
    unfold cosRatio
    rw [e, mul_neg, Real.cos_neg, mul_zero, Real.cos_zero]
    field_simp
    ring
  · rfl

/-- Eventually in `𝓝[≠] 0`, the point `h` is nonzero and `|2^N h| ≤ 1`. -/
theorem eventually_ne_and_abs_le (N : ℕ) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ≠ 0 ∧ |2 ^ N * h| ≤ 1 := by
  have hc : Tendsto (fun h : ℝ => |2 ^ N * h|) (𝓝 0) (𝓝 0) := by
    have := ((continuous_const.mul continuous_id).abs (f := fun h : ℝ => (2 : ℝ) ^ N * h)).tendsto
      (0 : ℝ)
    simpa using this
  have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), |2 ^ N * h| ≤ 1 :=
    (hc.eventually (gt_mem_nhds one_pos)).mono fun _ hx => hx.le
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with x hx h1x
  exact ⟨hx, h1x⟩

/-- **Divergence of the second difference quotient.** Let `0 ≤ a_j ≤ M` with `∑ a_j = ∞`.
Then `(2F_a(0) - F_a(h) - F_a(-h))/h² → +∞` as `h → 0`, `h ≠ 0`.

The quotient equals `∑ a_j q(2^j h)` with nonnegative terms (here `a_j ≥ 0` is used), so it
is at least the partial sum over `j < N`. If `0 < |h| ≤ 2^{-N}`, then `|2^j h| ≤ 1` and
`q(2^j h) ≥ 1/2` for `j < N`, so the quotient is at least `(1/2) ∑_{j<N} a_j`. Non-summability
makes these partial sums unbounded. The bound `a_j ≤ M` makes `F_a` a genuine sum. -/
theorem tendsto_secondDifference_atTop {a : ℕ → ℝ} {M : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hM : ∀ j, a j ≤ M) (hns : ¬ Summable a) :
    Tendsto (fun h : ℝ => (2 * lacunaryCos a 0 - lacunaryCos a h - lacunaryCos a (-h)) / h ^ 2)
      (𝓝[≠] 0) atTop := by
  have hM' : ∀ j, |a j| ≤ M := fun j => by rw [abs_of_nonneg (ha j)]; exact hM j
  have hpart := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).1 hns
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 hpart (2 * B)).exists_forall_of_atTop
  refine (eventually_ne_and_abs_le N).mono fun h ⟨hh, hNh⟩ => ?_
  have hS := hasSum_secondDifference hM' hh
  have hle := sum_le_hasSum (Finset.range N)
    (fun j _ => mul_nonneg (ha j) (cosRatio_nonneg _)) hS
  have hterm : ∀ j ∈ Finset.range N, a j * (1 / 2) ≤ a j * cosRatio (2 ^ j * h) := by
    intro j hj
    have hjN : (2 : ℝ) ^ j ≤ 2 ^ N :=
      pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj).le
    have hz : |2 ^ j * h| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)] at hNh
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
      exact le_trans (mul_le_mul_of_nonneg_right hjN (abs_nonneg h)) hNh
    have hz0 : 2 ^ j * h ≠ 0 := mul_ne_zero (by positivity) hh
    have hq := abs_cosRatio_sub_one_le hz0 hz
    have hsq : (2 ^ j * h) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 ^ j * h)]
    have : 1 / 2 ≤ cosRatio (2 ^ j * h) := by
      have := (abs_le.1 hq).1; linarith
    exact mul_le_mul_of_nonneg_left this (ha j)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have := hN N le_rfl
  linarith

/-- **Summable contrast.** If `a` is summable (for real sequences Lean's `Summable` is
absolute summability; no sign condition), then the second difference quotient converges to
`∑ a_j`. Here `|a_j| ≤ ∑ |a_k|` bounds the coefficients,
the quotient equals `∑ a_j q(2^j h)`, each term tends to `a_j` because `q z → 1`, and
`|a_j q(2^j h)| ≤ |a_j|` (as `0 ≤ q ≤ 1`) is a summable majorant for dominated convergence. -/
theorem tendsto_secondDifference_of_summable {a : ℕ → ℝ} (hs : Summable a) :
    Tendsto (fun h : ℝ => (2 * lacunaryCos a 0 - lacunaryCos a h - lacunaryCos a (-h)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (∑' j : ℕ, a j)) := by
  have habs : Summable fun j => |a j| := hs.abs
  have hM : ∀ j, |a j| ≤ ∑' k, |a k| := fun j =>
    habs.le_tsum j fun k _ => abs_nonneg (a k)
  have hlim : Tendsto (fun h : ℝ => ∑' j : ℕ, a j * cosRatio (2 ^ j * h)) (𝓝[≠] 0)
      (𝓝 (∑' j : ℕ, a j)) := by
    refine tendsto_tsum_of_dominated_convergence habs (fun k => ?_) ?_
    · have h1 : Tendsto (fun h : ℝ => cosRatio (2 ^ k * h)) (𝓝[≠] 0) (𝓝 1) := by
        rw [← tendsto_sub_nhds_zero_iff]
        have hc : Tendsto (fun h : ℝ => (2 ^ k * h) ^ 2 / 4) (𝓝[≠] 0) (𝓝 0) := by
          have hcont : Continuous fun h : ℝ => (2 ^ k * h) ^ 2 / 4 := by fun_prop
          simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ((eventually_ne_and_abs_le k).mono fun h ⟨hh, hk⟩ => ?_) hc
        rw [Real.norm_eq_abs]
        exact abs_cosRatio_sub_one_le (mul_ne_zero (by positivity) hh) hk
      simpa using h1.const_mul (a k)
    · refine Eventually.of_forall fun h k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cosRatio_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (cosRatio_le_one _)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hasSum_secondDifference hM hh).tsum_eq

/-- **Modulus comparison.** Let `ω` be monotone on `[0, ∞)` and subadditive there,
`ω(s + t) ≤ ω(s) + ω(t)` for `s, t ≥ 0`. Then for `h, L > 0`,
`ω(L) · min(1, h/L) ≤ 2 ω(h)`. No concavity is assumed.

Subadditivity at `s = t = 0` gives `ω(0) ≥ 0`, so `ω ≥ 0` on `[0, ∞)` by monotonicity.
If `L ≤ h`, monotonicity gives `ω(L) ≤ ω(h)`. If `h < L`, let `n = ⌈L/h⌉`; then `L ≤ nh`,
so `ω(L) ≤ ω(nh) ≤ n ω(h)` by subadditivity, and `nh < L + h < 2L`, so
`ω(L) · h/L ≤ ω(h) · nh/L ≤ 2ω(h)`. The constant `2` is sharp (`ω(r) = ⌈r⌉`). The hypotheses
are on the whole half-line. For a modulus given only on `[0, 1]` (with `h < L ≤ 1`), split
`[0, L]` into `⌈L/h⌉` equal pieces of length `≤ h` and use subadditivity inside the interval. -/
theorem modulus_mul_min_le {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Set.Ici 0))
    (hsub : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t) {h L : ℝ} (hh : 0 < h)
    (hL : 0 < L) : ω L * min 1 (h / L) ≤ 2 * ω h := by
  have h0 : 0 ≤ ω 0 := by
    have := hsub 0 0 le_rfl le_rfl
    simp only [add_zero] at this
    linarith
  have hωh : 0 ≤ ω h :=
    h0.trans (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hh.le) hh.le)
  have hωL : 0 ≤ ω L :=
    h0.trans (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hL.le) hL.le)
  rcases le_or_gt L h with hLh | hhL
  · have h1 : ω L ≤ ω h := hmono (Set.mem_Ici.2 hL.le) (Set.mem_Ici.2 hh.le) hLh
    calc ω L * min 1 (h / L) ≤ ω L * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hωL
      _ ≤ 2 * ω h := by linarith
  · have hmul : ∀ k : ℕ, ω ((k + 1 : ℕ) * h) ≤ (k + 1 : ℕ) * ω h := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hsub ((k + 1 : ℕ) * h) h (by positivity) hh.le
        rw [show ((k + 1 + 1 : ℕ) : ℝ) * h = (k + 1 : ℕ) * h + h by push_cast; ring]
        rw [show ((k + 1 + 1 : ℕ) : ℝ) * ω h = (k + 1 : ℕ) * ω h + ω h by push_cast; ring]
        linarith
    set n := ⌈L / h⌉₊ with hn
    have hLn : L ≤ n * h := by
      have := Nat.le_ceil (L / h)
      rwa [div_le_iff₀ hh] at this
    have hnL : (n : ℝ) * h < L + h := by
      have := Nat.ceil_lt_add_one (div_nonneg hL.le hh.le) (R := ℝ)
      have := mul_lt_mul_of_pos_right this hh
      rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
    have hn0 : n ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_mul] at hLn
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have h1 : ω L ≤ n * ω h := by
      have := hmul k
      rw [← Nat.succ_eq_add_one, ← hk] at this
      exact (hmono (Set.mem_Ici.2 hL.le) (Set.mem_Ici.2 (by positivity)) hLn).trans this
    have h2 : (n : ℝ) * h / L ≤ 2 := by
      rw [div_le_iff₀ hL]; linarith
    calc ω L * min 1 (h / L) ≤ ω L * (h / L) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hωL
      _ ≤ n * ω h * (h / L) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ω h * (n * h / L) := by ring
      _ ≤ ω h * 2 := mul_le_mul_of_nonneg_left h2 hωh
      _ = 2 * ω h := mul_comm _ _

end RicciFlow.Analysis.LacunarySecondDifference
