/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Averaging over projection centers: the shell calculation

Source page: `/geometric-measure-theory/grid-estimates.html` ("Averaging over projection
centers", Chapter 7, §21). In the deformation theorem a point `x` of a `d`-face `Q` of side `h`
is projected radially from a center `a` chosen uniformly in the concentric cube of side `h / 2`.
The bound for length expansion at `x` is about `h / |x - a|`. The page averages its `j`-th
power over `a` by splitting the centers into dyadic shells around `x`. This file checks the
explicit calculations of that argument. It proves no statement about currents, faces or
expectations; those are the page's and are not proved here.

* Fold-out `#bars` (inside the section `#question`). The planar shell
  `2^{-ℓ-1} < r ≤ 2^{-ℓ}` gives `2π ∫ dr = π 2^{-ℓ}` and `2π ∫ dr / r = 2π log 2`
  (`shell_length_integral`, `shell_area_integral`). Divided by the first shell they become
  `(1/2)^ℓ` and `1` (`length_bar_ratio`, `area_bar_ratio`), with partial sums `2(1 - 2^{-s})`
  and `s` (`length_bars_sum`, `area_bars_sum`); the second series diverges
  (`not_summable_area_bars`). Figure `#center-shells`: three shells give last bar `1/4` and
  sum `7/4` (`widget_three_shells`).
* Paragraph `#shells` (the proof of the boxed item `#estimates`). With `R = √d h`, the ball of
  radius `2^{-ℓ} R` has volume ratio `(2^{-ℓ} R)^d / (h/2)^d = (2√d)^d 2^{-ℓ d}` against the
  cube of side `h / 2` (`shell_probability_ratio`; the volume constant of the unit ball is a
  separate factor and is not treated here). On shell `ℓ`, `h / |x - a| < 2^{ℓ+1} / √d`
  (`shell_ratio_lt`). For an integer gap `d - j ≥ 1`,
  `∑_ℓ 2^{-ℓ(d-j)} = 1 / (1 - 2^{-(d-j)}) ≤ 2` (`tsum_shell_gap`, `tsum_shell_gap_le_two`).
  Consequently, if shell `ℓ` has weight `0 ≤ p ℓ ≤ K 2^{-ℓ d}` and the bound on it is
  `0 ≤ L ℓ ≤ M 2^ℓ`, then `∑_ℓ p ℓ (L ℓ)^j` converges and is at most `2 K M^j`
  (`summable_shell_mul_pow`, `tsum_shell_mul_pow_le`). At `j = d` the model weights
  `2^{-ℓ d}` and bounds `2^ℓ` give the series `∑ 1`, which diverges (`not_summable_shell_top`).
* Paragraph `#shells` (in the section `#average`), second assertion, and paragraph `#core`
  (in the section `#images`).
  For `ρ > 0` and `j ≤ d`, `ρ^{-j} ρ^d = ρ^{d-j}` (`core_factor_eq`), which is at most `1` when
  `ρ ≤ 1`, including at `j = d` (`core_factor_le_one`); for `j < d` it tends to `0` as `ρ → 0⁺`
  (`tendsto_core_factor`). No shell sum enters this bound.
-/

namespace RicciFlow.MeasureTheory.ProjectionCenterShells

open _root_.MeasureTheory Filter Topology

/-- The inner radius of shell `ℓ` is half of its outer radius: `2^{-ℓ-1} = 2^{-ℓ} / 2`. -/
lemma shell_inner_eq (ℓ : ℕ) : (2 : ℝ) ^ (-(ℓ : ℤ) - 1) = (2 : ℝ) ^ (-(ℓ : ℤ)) / 2 := by
  rw [zpow_sub_one₀ two_ne_zero, div_eq_mul_inv]

/-- The outer radius `2^{-ℓ}` written as a power of one half. -/
lemma two_zpow_neg (ℓ : ℕ) : (2 : ℝ) ^ (-(ℓ : ℤ)) = (1 / 2 : ℝ) ^ ℓ := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Zero is not between the two radii of shell `ℓ`, so `1 / r` is integrable on the shell. -/
lemma zero_notMem_shell (ℓ : ℕ) :
    (0 : ℝ) ∉ Set.uIcc ((2 : ℝ) ^ (-(ℓ : ℤ) - 1)) ((2 : ℝ) ^ (-(ℓ : ℤ))) := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ) - 1) := zpow_pos two_pos _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos two_pos _
  intro h
  rw [Set.mem_uIcc] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- Length bar of shell `ℓ` (fold-out `#bars`). The planar shell `2^{-ℓ-1} < r ≤ 2^{-ℓ}`
weighted by the circumference `2π r` contributes `∫ r⁻¹ · 2π r dr = 2π ∫ 1 dr` to the integral
of the length factor `r⁻¹`; it equals `π 2^{-ℓ}`, half of the previous shell. -/
theorem shell_length_integral (ℓ : ℕ) :
    2 * Real.pi * (∫ _ in (2 : ℝ) ^ (-(ℓ : ℤ) - 1)..(2 : ℝ) ^ (-(ℓ : ℤ)), (1 : ℝ)) =
      Real.pi * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rw [integral_one, shell_inner_eq]
  ring

/-- Area bar of shell `ℓ` (fold-out `#bars`). For the area factor `r⁻²` the shell contributes
`2π ∫ dr / r = 2π log 2`, the same amount for every `ℓ`: this is the logarithmic divergence. -/
theorem shell_area_integral (ℓ : ℕ) :
    2 * Real.pi * (∫ r in (2 : ℝ) ^ (-(ℓ : ℤ) - 1)..(2 : ℝ) ^ (-(ℓ : ℤ)), r⁻¹) =
      2 * Real.pi * Real.log 2 := by
  rw [integral_inv (zero_notMem_shell ℓ), shell_inner_eq]
  have h2 : (2 : ℝ) ^ (-(ℓ : ℤ)) ≠ 0 := (zpow_pos two_pos _).ne'
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h2]

/-- Normalized length bars (fold-out `#bars`): dividing the length bar of shell `ℓ` by that of
the first shell `1/2 < r ≤ 1` gives `(1/2)^ℓ`. -/
theorem length_bar_ratio (ℓ : ℕ) :
    2 * Real.pi * (∫ _ in (2 : ℝ) ^ (-(ℓ : ℤ) - 1)..(2 : ℝ) ^ (-(ℓ : ℤ)), (1 : ℝ)) /
        (2 * Real.pi * (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ))) = (1 / 2 : ℝ) ^ ℓ := by
  have h0 : 2 * Real.pi * (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) = Real.pi := by
    rw [integral_one]
    ring
  rw [shell_length_integral, h0, mul_div_cancel_left₀ _ Real.pi_ne_zero, two_zpow_neg]

/-- Normalized area bars (fold-out `#bars`): every area bar equals the first one, so each
normalized bar is `1`. -/
theorem area_bar_ratio (ℓ : ℕ) :
    2 * Real.pi * (∫ r in (2 : ℝ) ^ (-(ℓ : ℤ) - 1)..(2 : ℝ) ^ (-(ℓ : ℤ)), r⁻¹) /
        (2 * Real.pi * (∫ r in (1 / 2 : ℝ)..1, r⁻¹)) = 1 := by
  have hz : (0 : ℝ) ∉ Set.uIcc (1 / 2 : ℝ) 1 := by
    intro h
    rw [Set.mem_uIcc] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h0 : 2 * Real.pi * (∫ r in (1 / 2 : ℝ)..1, r⁻¹) = 2 * Real.pi * Real.log 2 := by
    rw [integral_inv hz]
    norm_num
  have hpos : 0 < 2 * Real.pi * Real.log 2 :=
    mul_pos (mul_pos two_pos Real.pi_pos) (Real.log_pos one_lt_two)
  rw [shell_area_integral, h0, div_self hpos.ne']

/-- Partial sums of the normalized length bars (fold-out `#bars`): the first `s` shells give
`1 + 1/2 + ⋯ + (1/2)^{s-1} = 2(1 - 2^{-s})`, always below `2`. -/
theorem length_bars_sum (s : ℕ) :
    (∑ ℓ ∈ Finset.range s, (1 / 2 : ℝ) ^ ℓ) = 2 * (1 - (1 / 2 : ℝ) ^ s) := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

/-- Partial sums of the normalized area bars (fold-out `#bars`): `s` shells give `s`. -/
theorem area_bars_sum (s : ℕ) : (∑ _ ∈ Finset.range s, (1 : ℝ)) = (s : ℝ) := by
  simp

/-- The normalized area bars are not summable (fold-out `#bars`, "The second sum diverges"). -/
theorem not_summable_area_bars : ¬Summable (fun _ : ℕ => (1 : ℝ)) := fun h =>
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- The figure `#center-shells` at three shells: the last length bar is `(1/2)^2 = 1/4` and the
sum of the three bars is `7/4`. -/
theorem widget_three_shells :
    (1 / 2 : ℝ) ^ 2 = 1 / 4 ∧ (∑ ℓ ∈ Finset.range 3, (1 / 2 : ℝ) ^ ℓ) = 7 / 4 := by
  norm_num [Finset.sum_range_succ]

/-- The comparison ratio `2^{-(d-j)}` is strictly below one when the gap `d - j` is at least
one; `j < d` is used here. -/
lemma gap_ratio_lt_one {j d : ℕ} (hjd : j < d) : (1 / 2 : ℝ) ^ (d - j) < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- The shell series of paragraph `#shells`: for natural numbers `j < d`,
`∑_{ℓ ≥ 0} 2^{-ℓ(d-j)} = 1 / (1 - 2^{-(d-j)})`. -/
theorem tsum_shell_gap {j d : ℕ} (hjd : j < d) :
    (∑' ℓ : ℕ, ((1 / 2 : ℝ) ^ (d - j)) ^ ℓ) = 1 / (1 - (1 / 2 : ℝ) ^ (d - j)) := by
  rw [tsum_geometric_of_lt_one (by positivity) (gap_ratio_lt_one hjd)]
  exact (one_div _).symm

/-- The integer gap bound of paragraph `#shells`: for `j < d` the shell series is at most `2`,
because `d - j ≥ 1` forces the ratio `2^{-(d-j)} ≤ 1/2`. -/
theorem tsum_shell_gap_le_two {j d : ℕ} (hjd : j < d) :
    (∑' ℓ : ℕ, ((1 / 2 : ℝ) ^ (d - j)) ^ ℓ) ≤ 2 := by
  rw [tsum_shell_gap hjd]
  have hq : (1 / 2 : ℝ) ^ (d - j) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Termwise comparison: under the shell hypotheses, `p ℓ (L ℓ)^j ≤ K M^j (2^{-(d-j)})^ℓ`.
The weight bound `p ℓ ≤ K 2^{-ℓ d}` and the bound `L ℓ ≤ M 2^ℓ` are multiplied before summing;
`j ≤ d` lets `2^{-ℓ d} 2^{ℓ j}` combine to `2^{-ℓ(d-j)}`. -/
lemma shell_term_le {j d : ℕ} (hjd : j ≤ d) (p L : ℕ → ℝ) (K M : ℝ)
    (hp : ∀ ℓ, p ℓ ≤ K * (1 / 2 : ℝ) ^ (ℓ * d)) (hL0 : ∀ ℓ, 0 ≤ L ℓ)
    (hL : ∀ ℓ, L ℓ ≤ M * 2 ^ ℓ) (hK : 0 ≤ K) (ℓ : ℕ) :
    p ℓ * L ℓ ^ j ≤ K * M ^ j * ((1 / 2 : ℝ) ^ (d - j)) ^ ℓ := by
  obtain ⟨g, rfl⟩ : ∃ g, d = j + g := ⟨d - j, by omega⟩
  have hab : (1 / 2 : ℝ) ^ (ℓ * j) * (2 : ℝ) ^ (ℓ * j) = 1 := by
    rw [← mul_pow]
    norm_num
  calc p ℓ * L ℓ ^ j ≤ (K * (1 / 2 : ℝ) ^ (ℓ * (j + g))) * (M * 2 ^ ℓ) ^ j :=
        mul_le_mul (hp ℓ) (pow_le_pow_left₀ (hL0 ℓ) (hL ℓ) j) (pow_nonneg (hL0 ℓ) j)
          (mul_nonneg hK (by positivity))
    _ = K * M ^ j * ((1 / 2 : ℝ) ^ (j + g - j)) ^ ℓ := by
        rw [Nat.add_sub_cancel_left]
        linear_combination (K * M ^ j * (1 / 2 : ℝ) ^ (ℓ * g)) * hab

/-- The constant `K` of the weight bound is nonnegative, as the weight of shell `0` shows. -/
lemma weight_const_nonneg {d : ℕ} (p : ℕ → ℝ) (K : ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ)
    (hp : ∀ ℓ, p ℓ ≤ K * (1 / 2 : ℝ) ^ (ℓ * d)) : 0 ≤ K := by
  have := (hp0 0).trans (hp 0)
  simpa using this

/-- The constant `M` of the expansion bound is nonnegative, as shell `0` shows. -/
lemma bound_const_nonneg (L : ℕ → ℝ) (M : ℝ) (hL0 : ∀ ℓ, 0 ≤ L ℓ)
    (hL : ∀ ℓ, L ℓ ≤ M * 2 ^ ℓ) : 0 ≤ M := by
  have := (hL0 0).trans (hL 0)
  simpa using this

/-- Summability of the averaged `j`-th power (paragraph `#shells`). Shell `ℓ` has probability
weight `0 ≤ p ℓ ≤ K 2^{-ℓ d}` and on it the expansion bound satisfies `0 ≤ L ℓ ≤ M 2^ℓ`. For
`j < d` the series `∑ p ℓ (L ℓ)^j` converges, by comparison with the geometric series of ratio
`2^{-(d-j)} < 1`. -/
theorem summable_shell_mul_pow {j d : ℕ} (hjd : j < d) (p L : ℕ → ℝ) (K M : ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp : ∀ ℓ, p ℓ ≤ K * (1 / 2 : ℝ) ^ (ℓ * d)) (hL0 : ∀ ℓ, 0 ≤ L ℓ)
    (hL : ∀ ℓ, L ℓ ≤ M * 2 ^ ℓ) : Summable (fun ℓ => p ℓ * L ℓ ^ j) :=
  Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (hp0 ℓ) (pow_nonneg (hL0 ℓ) j))
    (shell_term_le hjd.le p L K M hp hL0 hL (weight_const_nonneg p K hp0 hp))
    ((summable_geometric_of_lt_one (by positivity) (gap_ratio_lt_one hjd)).mul_left _)

/-- The first average bound of the boxed item `#estimates`, in the shell form of paragraph
`#shells`: under the hypotheses of `summable_shell_mul_pow`, with `j < d`,
`∑_ℓ p ℓ (L ℓ)^j ≤ 2 K M^j`. The factor `2` is the integer gap bound
`tsum_shell_gap_le_two`. -/
theorem tsum_shell_mul_pow_le {j d : ℕ} (hjd : j < d) (p L : ℕ → ℝ) (K M : ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp : ∀ ℓ, p ℓ ≤ K * (1 / 2 : ℝ) ^ (ℓ * d)) (hL0 : ∀ ℓ, 0 ≤ L ℓ)
    (hL : ∀ ℓ, L ℓ ≤ M * 2 ^ ℓ) : (∑' ℓ, p ℓ * L ℓ ^ j) ≤ 2 * K * M ^ j := by
  have hK := weight_const_nonneg p K hp0 hp
  have hM := bound_const_nonneg L M hL0 hL
  have hg := summable_geometric_of_lt_one (by positivity) (gap_ratio_lt_one hjd)
  calc (∑' ℓ, p ℓ * L ℓ ^ j)
      ≤ ∑' ℓ : ℕ, K * M ^ j * ((1 / 2 : ℝ) ^ (d - j)) ^ ℓ :=
        (summable_shell_mul_pow hjd p L K M hp0 hp hL0 hL).tsum_le_tsum
          (shell_term_le hjd.le p L K M hp hL0 hL hK) (hg.mul_left _)
    _ = K * M ^ j * ∑' ℓ : ℕ, ((1 / 2 : ℝ) ^ (d - j)) ^ ℓ := tsum_mul_left
    _ ≤ K * M ^ j * 2 :=
        mul_le_mul_of_nonneg_left (tsum_shell_gap_le_two hjd) (by positivity)
    _ = 2 * K * M ^ j := by ring

/-- Top dimension (section `#last`): with the model weights `2^{-ℓ d}` and bounds `2^ℓ`,
the `d`-th power gives the term `1` on every shell, and the series diverges, matching the
page's remark that the shell sum at `j = d` adds a constant over infinitely many scales. That
no other method gives the bound is not claimed. -/
theorem not_summable_shell_top (d : ℕ) :
    ¬Summable (fun ℓ : ℕ => (1 / 2 : ℝ) ^ (ℓ * d) * ((2 : ℝ) ^ ℓ) ^ d) := by
  have h : (fun ℓ : ℕ => (1 / 2 : ℝ) ^ (ℓ * d) * ((2 : ℝ) ^ ℓ) ^ d) = fun _ => (1 : ℝ) := by
    funext ℓ
    rw [← pow_mul, ← mul_pow]
    norm_num
  rw [h]
  exact not_summable_area_bars

/-- The core factor (paragraph `#shells`, second assertion): for `ρ > 0` and `j ≤ d`, the
expansion factor `ρ^{-j}` times the probability factor `ρ^d` is `ρ^{d-j}`. The hypothesis
`ρ > 0` is needed: at `ρ = 0`, `j = d = 1` the left side is `0` and the right side `1`. -/
theorem core_factor_eq {ρ : ℝ} (hρ : 0 < ρ) {j d : ℕ} (hjd : j ≤ d) :
    ρ ^ (-(j : ℤ)) * ρ ^ d = ρ ^ (d - j) := by
  have h : ρ ^ d = ρ ^ j * ρ ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjd]
  rw [zpow_neg, zpow_natCast, h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]

/-- The core factor is at most one for `0 < ρ ≤ 1` and `j ≤ d`, including `j = d`, where
`ρ^d` cancels `ρ^{-d}` (paragraph `#shells`; section `#last`). -/
theorem core_factor_le_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {j d : ℕ} (hjd : j ≤ d) :
    ρ ^ (-(j : ℤ)) * ρ ^ d ≤ 1 := by
  rw [core_factor_eq hρ hjd]
  exact pow_le_one₀ hρ.le hρ1

/-- For `j < d` the core factor `ρ^{-j} ρ^d` tends to `0` as `ρ → 0⁺` (paragraph `#core`,
where the page notes that the third bound vanishes in the limit because `d - j > 0`). -/
theorem tendsto_core_factor {j d : ℕ} (hjd : j < d) :
    Tendsto (fun ρ : ℝ => ρ ^ (-(j : ℤ)) * ρ ^ d) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun ρ : ℝ => ρ ^ (d - j)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow (d - j)).tendsto' 0 0 (zero_pow (by omega))).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (core_factor_eq hρ hjd.le).symm

/-- Shell probability (paragraph `#shells`): with `R = √d h`, the ball of radius `2^{-ℓ} R`
and the cube of side `h / 2` have the volume ratio `(2^{-ℓ} R)^d / (h/2)^d = (2√d)^d 2^{-ℓ d}`,
up to the unit-ball volume, which is not included. The hypothesis `h > 0` makes the
denominator nonzero. -/
theorem shell_probability_ratio (d ℓ : ℕ) {h : ℝ} (hh : 0 < h) :
    ((2 : ℝ) ^ (-(ℓ : ℤ)) * (Real.sqrt d * h)) ^ d / (h / 2) ^ d =
      (2 * Real.sqrt d) ^ d * (1 / 2 : ℝ) ^ (ℓ * d) := by
  have key : ∀ u : ℝ, 2 * u = 1 →
      (u ^ ℓ * (Real.sqrt d * h)) ^ d = (2 * Real.sqrt d) ^ d * u ^ (ℓ * d) * (h * u) ^ d := by
    intro u hu
    calc (u ^ ℓ * (Real.sqrt d * h)) ^ d
        = (u ^ ℓ * (Real.sqrt d * h)) ^ d * (2 * u) ^ d := by rw [hu, one_pow, mul_one]
      _ = (2 * Real.sqrt d) ^ d * u ^ (ℓ * d) * (h * u) ^ d := by ring
  rw [div_eq_iff (pow_ne_zero _ (by positivity)), two_zpow_neg, div_eq_mul_one_div h 2]
  exact key _ (by norm_num)

/-- On shell `ℓ` (paragraph `#shells`): if `2^{-ℓ-1} √d h < t` with `d ≥ 1` and `h > 0`, then
`h / t < 2^{ℓ+1} / √d`. Here `t` plays the role of the distance `|x - a|`. -/
theorem shell_ratio_lt {d : ℕ} (hd : 0 < d) (ℓ : ℕ) {h t : ℝ} (hh : 0 < h)
    (ht : (2 : ℝ) ^ (-(ℓ : ℤ) - 1) * (Real.sqrt d * h) < t) :
    h / t < 2 ^ (ℓ + 1) / Real.sqrt d := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hc : 0 < (2 : ℝ) ^ (-(ℓ : ℤ) - 1) * (Real.sqrt d * h) :=
    mul_pos (zpow_pos two_pos _) (mul_pos hsd hh)
  have hz : (2 : ℝ) ^ (-(ℓ : ℤ) - 1) = (1 / 2 : ℝ) ^ (ℓ + 1) := by
    rw [show -(ℓ : ℤ) - 1 = -((ℓ + 1 : ℕ) : ℤ) by push_cast; ring, two_zpow_neg]
  have e : (1 / 2 : ℝ) ^ (ℓ + 1) * 2 ^ (ℓ + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc h / t < h / ((2 : ℝ) ^ (-(ℓ : ℤ) - 1) * (Real.sqrt d * h)) :=
        div_lt_div_of_pos_left hh hc ht
    _ = 2 ^ (ℓ + 1) / Real.sqrt d := by
        rw [hz] at hc ⊢
        rw [div_eq_div_iff hc.ne' hsd.ne']
        linear_combination (-(h * Real.sqrt d)) * e

end RicciFlow.MeasureTheory.ProjectionCenterShells
