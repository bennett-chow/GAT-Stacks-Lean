/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Stacked disks: an area ratio without a limit

Source: `/geometric-measure-theory/patches.html`, "Rectifiable sets and smooth patches"
(Chapter 4, §1), the `#question` section, the `#stacked-disks` figure, the `#oscillation`
section, the `#plot` fold-out, the `#smaller` section, the `#tests` paragraph and the
`#rational-planes` paragraph (inside the `#definition` section).

**The example.** In `ℝ³` take the horizontal plane through the origin and, for `j ≥ 1`, the
horizontal disk `D_j` of radius `h_j = 2^{-j}` centered on the vertical axis at height `h_j`. The
open ball `B_r(0)` cuts the plane at height `h` in an open disk of squared radius `r² - h²` when
`r > h` and misses that plane when `r ≤ h`. Both disks are centered on the axis, so, on the page,
`D_j ∩ B_r(0)` has area `π min {h_j², max 0 (r² - h_j²)}`. In Lean the heights are indexed from
zero, `ht j = (1/2)^(j+1)`, and

* `extra r = ∑' j, min (ht j ^ 2) (max 0 (r ^ 2 - ht j ^ 2))`

is the series that the page identifies with the area of the added disks inside `B_r(0)`,
divided by `π`. The plane contributes `π r²`, so the page's area ratio
`𝓗²(M ∩ B_r(0)) / (π r²)` is `1 + extra r / r ^ 2`. The reduction of the
area of `M ∩ B_r(0)` to this series (a computation with Hausdorff measure) is not proved here;
everything below is about the explicit series.

**What is proved.**

* `tsum_ht_sq`: `∑ h_j² = 1/3`, so the disks add total area `π/3`; `extra_le_third`.
* `extra_eq_of_mem_Icc`: for `h = 2^{-N}` with `N ≥ 1` and `h ≤ r ≤ 2h`,
  `extra r = h²/3 + min (h², r² - h²)`. Disks higher than `h` contribute nothing (for them
  `r² ≤ 4h² ≤ h_j²`), the disk at height `h` contributes `min (h², r² - h²)`, and every lower
  disk lies inside the ball (`r² - h_j² ≥ 3h²/4 ≥ h_j²`), contributing `h²/3` in total.
* `ratio_at_height`, `ratio_at_sqrt_two_mul`: the ratio is `4/3` at `r = h` and `5/3` at `r = √2 h`.
  At `r = h` the disk at height `h` contributes `0`, because its center lies outside the open ball.
  Hence `not_tendsto_ratio`: the series ratio has no limit as `r → 0⁺` (that the density of `M` at
  the origin fails to exist follows once the reduction above is proved).
* `ratio_eq_of_le_sqrt_two_mul`, `ratio_eq_of_sqrt_two_mul_le`, `ratio_strictMonoOn`,
  `ratio_strictAntiOn`, `ratio_mem_Icc`: the graph of the `#plot` fold-out. On `[h, √2 h]` the
  ratio is `2 - 2h²/(3r²)` and strictly increasing, on `[√2 h, 2h]` it is `1 + 4h²/(3r²)` and
  strictly decreasing, and on `[h, 2h]` it stays in `[4/3, 5/3]`.
* `extra_two_le`, `tendsto_ratio_two`: with radii `h_j²` instead,
  `extra₂ r = ∑' j, min (ht j ^ 4) (max 0 (r ^ 2 - ht j ^ 2)) ≤ (16/15) r⁴` for every `r > 0` (the
  page's `#small-plot` fold-out states it for `0 < r ≤ 1`), using `∑ 16^{-i} = 16/15`
  (`tsum_sixteenth`); hence that ratio tends to `1`. `magnified_bound` is the algebra of the
  `#tests` paragraph.
* `rational_plane_disk`: a plane at distance `0 ≤ d < r/2` from the center cuts `B_r` in a disk
  of squared radius `r² - d² > (3/4) r²` (`#rational-planes`); the statement compares squared
  radii only.

The statements about centers (`#centers`) and about rectifiability are not formalized here.
-/

namespace RicciFlow.MeasureTheory.StackedDiskRatios

open Filter Topology

/-- The height (and radius) of the `(j+1)`-st disk: `ht j = 2^{-(j+1)}`. The page indexes the
disks from one, `h_j = 2^{-j}` for `j ≥ 1`. -/
noncomputable def ht (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

/-- Area of the disks of radius `h_j` inside the open ball `B_r(0)`, divided by `π`. The disk at
height `h` meets the ball in a concentric disk of squared radius `min (h², max 0 (r² - h²))`;
the `max 0` makes a disk with `h ≥ r` contribute `0`. -/
noncomputable def extra (r : ℝ) : ℝ :=
  ∑' j, min (ht j ^ 2) (max 0 (r ^ 2 - ht j ^ 2))

/-- The same quantity for the second example, where the disk at height `h` has radius `h²`
(squared radius `h⁴`). -/
noncomputable def extra₂ (r : ℝ) : ℝ :=
  ∑' j, min (ht j ^ 4) (max 0 (r ^ 2 - ht j ^ 2))

lemma ht_pos (j : ℕ) : 0 < ht j := by unfold ht; positivity

lemma ht_succ (j : ℕ) : ht (j + 1) = ht j * (1 / 2) := by unfold ht; rw [pow_succ]

lemma ht_sq (j : ℕ) : ht j ^ 2 = 1 / 4 * (1 / 4 : ℝ) ^ j := by
  induction j with
  | zero => norm_num [ht]
  | succ j ih => rw [ht_succ, mul_pow, ih, pow_succ]; ring

lemma ht_pow_four (j : ℕ) : ht j ^ 4 = 1 / 16 * (1 / 16 : ℝ) ^ j := by
  induction j with
  | zero => norm_num [ht]
  | succ j ih => rw [ht_succ, mul_pow, ih, pow_succ]; ring

lemma summable_ht_sq : Summable (fun j => ht j ^ 2) := by
  simp_rw [ht_sq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma summable_ht_pow_four : Summable (fun j => ht j ^ 4) := by
  simp_rw [ht_pow_four]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- The squared heights sum to `1/3`: the disks of radius `h_j` add total area
`π ∑_{j ≥ 1} 4^{-j} = π/3` (`#question`). -/
theorem tsum_ht_sq : ∑' j, ht j ^ 2 = 1 / 3 := by
  simp_rw [ht_sq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The geometric series `∑_{i ≥ 0} 16^{-i} = 16/15` used in the `#smaller` section. -/
theorem tsum_sixteenth : ∑' i : ℕ, (1 / 16 : ℝ) ^ i = 16 / 15 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The tail of the squared heights from index `k` on: `∑_{i} ht (i + k)² = (4/3) ht k²`. -/
lemma tsum_ht_sq_nat_add (k : ℕ) : ∑' i, ht (i + k) ^ 2 = 4 / 3 * ht k ^ 2 := by
  have h : ∀ i, ht (i + k) ^ 2 = ht k ^ 2 * (1 / 4 : ℝ) ^ i := by
    intro i; rw [ht_sq, ht_sq, pow_add]; ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma tsum_ht_pow_four_nat_add (k : ℕ) :
    ∑' i, ht (i + k) ^ 4 = 16 / 15 * ht k ^ 4 := by
  have h : ∀ i, ht (i + k) ^ 4 = ht k ^ 4 * (1 / 16 : ℝ) ^ i := by
    intro i; rw [ht_pow_four, ht_pow_four, pow_add]; ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_sixteenth]
  ring

lemma term_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : 0 ≤ min a (max 0 b) :=
  le_min ha (le_max_left _ _)

lemma summable_extra_terms (r : ℝ) :
    Summable (fun j => min (ht j ^ 2) (max 0 (r ^ 2 - ht j ^ 2))) :=
  summable_ht_sq.of_nonneg_of_le (fun j => term_nonneg (by positivity) _)
    (fun j => min_le_left _ _)

lemma summable_extra₂_terms (r : ℝ) :
    Summable (fun j => min (ht j ^ 4) (max 0 (r ^ 2 - ht j ^ 2))) :=
  summable_ht_pow_four.of_nonneg_of_le (fun j => term_nonneg (by positivity) _)
    (fun j => min_le_left _ _)

/-- The extra area is nonnegative. -/
theorem extra_nonneg (r : ℝ) : 0 ≤ extra r :=
  tsum_nonneg fun j => term_nonneg (by positivity) _

/-- Every ball meets at most the total extra area `π/3`: `extra r ≤ 1/3`. -/
theorem extra_le_third (r : ℝ) : extra r ≤ 1 / 3 := by
  rw [← tsum_ht_sq]
  exact (summable_extra_terms r).tsum_le_tsum (fun j => min_le_left _ _) summable_ht_sq

/-- **Extra area between `h` and `2h`** (`#plot`). Let `h = 2^{-N}` with `N ≥ 1` and
`h ≤ r ≤ 2h`. The disks above height `h` lie outside the ball (`r² ≤ 4h² ≤ h_j²`), the disk at
height `h` meets it in squared radius `min (h², r² - h²)` (here `r ≥ h` removes the `max 0`),
and every lower disk lies inside (`r² - h_j² ≥ h² - h²/4 ≥ h_j²`), contributing
`h² (1/4 + 1/16 + ⋯) = h²/3`. -/
theorem extra_eq_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {h r : ℝ} (hh : h = (1 / 2 : ℝ) ^ N)
    (hhr : h ≤ r) (hr : r ≤ 2 * h) :
    extra r = h ^ 2 / 3 + min (h ^ 2) (r ^ 2 - h ^ 2) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : h = ht M := hh
  have hpos : 0 < h := hM ▸ ht_pos M
  have hr0 : 0 ≤ r := hpos.le.trans hhr
  have hr2 : h ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hpos.le hhr 2
  have hr4 : r ^ 2 ≤ 4 * h ^ 2 := by nlinarith
  set g : ℕ → ℝ := fun j => min (ht j ^ 2) (max 0 (r ^ 2 - ht j ^ 2)) with hg
  -- the disks above height `h`
  have hlow : ∀ j < M, g j = 0 := by
    intro j hj
    have h2 : 2 * h ≤ ht j := by
      have : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hM, ht, ht, pow_succ]; linarith
    have : r ^ 2 ≤ ht j ^ 2 := by nlinarith
    simp only [hg, max_eq_left (by linarith : r ^ 2 - ht j ^ 2 ≤ 0), min_eq_right
      (by positivity : (0 : ℝ) ≤ ht j ^ 2)]
  -- the disk at height `h`
  have hmid : g M = min (h ^ 2) (r ^ 2 - h ^ 2) := by
    simp only [hg, ← hM, max_eq_right (by linarith : (0 : ℝ) ≤ r ^ 2 - h ^ 2)]
  -- the disks below height `h`
  have hhigh : ∀ i, g (i + (M + 1)) = ht (i + (M + 1)) ^ 2 := by
    intro i
    have h2 : ht (i + (M + 1)) ≤ h / 2 := by
      have : (1 / 2 : ℝ) ^ (i + (M + 1) + 1) ≤ (1 / 2 : ℝ) ^ (M + 1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [hM]; unfold ht; rw [pow_succ (1 / 2 : ℝ) (M + 1)] at this; linarith
    have h0 : 0 < ht (i + (M + 1)) := ht_pos _
    have : 2 * ht (i + (M + 1)) ^ 2 ≤ r ^ 2 := by nlinarith
    simp only [hg, max_eq_right (by linarith : (0 : ℝ) ≤ r ^ 2 - ht (i + (M + 1)) ^ 2),
      min_eq_left (by linarith : ht (i + (M + 1)) ^ 2 ≤ r ^ 2 - ht (i + (M + 1)) ^ 2)]
  have hsum : ∑ i ∈ Finset.range (M + 1), g i + ∑' i, g (i + (M + 1)) = extra r :=
    (summable_extra_terms r).sum_add_tsum_nat_add (M + 1)
  rw [← hsum, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => hlow j
    (Finset.mem_range.mp hj)), hmid]
  simp_rw [hhigh]
  rw [tsum_ht_sq_nat_add, ht_succ, ← hM]
  ring

/-- At `r = h = 2^{-N}` (`N ≥ 1`) the extra area is `π h²/3`: the center of the disk at height
`h` is outside the open ball, so only the lower disks count (`#oscillation`). -/
theorem extra_at_height {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h = (1 / 2 : ℝ) ^ N) :
    extra h = h ^ 2 / 3 := by
  have hpos : 0 < h := by rw [hh]; positivity
  rw [extra_eq_of_mem_Icc hN hh le_rfl (by linarith), sub_self,
    min_eq_right (by positivity : (0 : ℝ) ≤ h ^ 2), add_zero]

lemma sqrt_two_mul_sq (h : ℝ) : (Real.sqrt 2 * h) ^ 2 = 2 * h ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma one_le_sqrt_two : 1 ≤ Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- At `r = √2 h` with `h = 2^{-N}` (`N ≥ 1`) the whole disk at height `h` (but for its
boundary circle) and every lower disk lie in the ball: extra area `π h² (4/3)`. -/
theorem extra_at_sqrt_two_mul {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h = (1 / 2 : ℝ) ^ N) :
    extra (Real.sqrt 2 * h) = 4 / 3 * h ^ 2 := by
  have hpos : 0 < h := by rw [hh]; positivity
  rw [extra_eq_of_mem_Icc hN hh (by nlinarith [one_le_sqrt_two])
    (by nlinarith [sqrt_two_le_two]), sqrt_two_mul_sq,
    min_eq_left (by linarith : h ^ 2 ≤ 2 * h ^ 2 - h ^ 2)]
  ring

/-- **Ratio `4/3`** at the radii `r = h = 2^{-N}`, `N ≥ 1`. -/
theorem ratio_at_height {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h = (1 / 2 : ℝ) ^ N) :
    1 + extra h / h ^ 2 = 4 / 3 := by
  have hpos : 0 < h := by rw [hh]; positivity
  rw [extra_at_height hN hh]
  field_simp
  ring

/-- **Ratio `5/3`** at the radii `r = √2 h`, `h = 2^{-N}`, `N ≥ 1`. -/
theorem ratio_at_sqrt_two_mul {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h = (1 / 2 : ℝ) ^ N) :
    1 + extra (Real.sqrt 2 * h) / (Real.sqrt 2 * h) ^ 2 = 5 / 3 := by
  have hpos : 0 < h := by rw [hh]; positivity
  rw [extra_at_sqrt_two_mul hN hh, sqrt_two_mul_sq]
  field_simp
  ring

/-- **No limit of the series ratio.** The ratio `1 + extra r / r²` has no limit as `r → 0⁺`:
it equals `4/3` along `r = 2^{-N}` and `5/3` along `r = √2 · 2^{-N}`, and both sequences of
radii tend to `0` through positive values. -/
theorem not_tendsto_ratio (L : ℝ) :
    ¬ Filter.Tendsto (fun r => 1 + extra r / r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  intro H
  have ha0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have ha : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha0, Eventually.of_forall fun n => by
      simp only [Set.mem_Ioi]; positivity⟩
  have hb : Tendsto (fun n : ℕ => Real.sqrt 2 * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using ha0.const_mul (Real.sqrt 2)
    · simp only [Set.mem_Ioi]; positivity
  have h1 := H.comp ha
  have h2 := H.comp hb
  have e1 : ((fun r => 1 + extra r / r ^ 2) ∘ fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) =
      fun _ => 4 / 3 := funext fun n => ratio_at_height (by omega : 1 ≤ n + 1) rfl
  have e2 : ((fun r => 1 + extra r / r ^ 2) ∘
      fun n : ℕ => Real.sqrt 2 * (1 / 2 : ℝ) ^ (n + 1)) = fun _ => 5 / 3 :=
    funext fun n => ratio_at_sqrt_two_mul (by omega : 1 ≤ n + 1) rfl
  rw [e1] at h1
  rw [e2] at h2
  have := (tendsto_nhds_unique tendsto_const_nhds h1).trans
    (tendsto_nhds_unique tendsto_const_nhds h2).symm
  norm_num at this

/-- On `[h, √2 h]` (`h = 2^{-N}`, `N ≥ 1`) the area ratio is `2 - 2h²/(3r²)`: here
`r² - h² ≤ h²`, so the disk at height `h` contributes `r² - h²`. -/
theorem ratio_eq_of_le_sqrt_two_mul {N : ℕ} (hN : 1 ≤ N) {h r : ℝ}
    (hh : h = (1 / 2 : ℝ) ^ N) (hhr : h ≤ r) (hr : r ≤ Real.sqrt 2 * h) :
    1 + extra r / r ^ 2 = 2 - 2 * h ^ 2 / (3 * r ^ 2) := by
  have hpos : 0 < h := by rw [hh]; positivity
  have hr0 : 0 < r := hpos.trans_le hhr
  have hr2 : r ^ 2 ≤ 2 * h ^ 2 := by
    rw [← sqrt_two_mul_sq]; exact pow_le_pow_left₀ hr0.le hr 2
  rw [extra_eq_of_mem_Icc hN hh hhr (hr.trans (by nlinarith [sqrt_two_le_two])),
    min_eq_right (by linarith : r ^ 2 - h ^ 2 ≤ h ^ 2)]
  field_simp
  ring

/-- On `[√2 h, 2h]` (`h = 2^{-N}`, `N ≥ 1`) the area ratio is `1 + 4h²/(3r²)`: here
`r² - h² ≥ h²`, so the whole disk at height `h` counts. -/
theorem ratio_eq_of_sqrt_two_mul_le {N : ℕ} (hN : 1 ≤ N) {h r : ℝ}
    (hh : h = (1 / 2 : ℝ) ^ N) (hhr : Real.sqrt 2 * h ≤ r) (hr : r ≤ 2 * h) :
    1 + extra r / r ^ 2 = 1 + 4 * h ^ 2 / (3 * r ^ 2) := by
  have hpos : 0 < h := by rw [hh]; positivity
  have hsh : h ≤ Real.sqrt 2 * h := by nlinarith [one_le_sqrt_two]
  have hr0 : 0 < r := hpos.trans_le (hsh.trans hhr)
  have hr2 : 2 * h ^ 2 ≤ r ^ 2 := by
    rw [← sqrt_two_mul_sq]; exact pow_le_pow_left₀ (by positivity) hhr 2
  rw [extra_eq_of_mem_Icc hN hh (hsh.trans hhr) hr,
    min_eq_left (by linarith : h ^ 2 ≤ r ^ 2 - h ^ 2)]
  field_simp
  ring

/-- The area ratio increases strictly on `[h, √2 h]` (`h = 2^{-N}`, `N ≥ 1`). -/
theorem ratio_strictMonoOn {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h = (1 / 2 : ℝ) ^ N) :
    StrictMonoOn (fun r => 1 + extra r / r ^ 2) (Set.Icc h (Real.sqrt 2 * h)) := by
  have hpos : 0 < h := by rw [hh]; positivity
  intro a ha b hb hab
  have ha0 : 0 < a := hpos.trans_le ha.1
  simp only
  rw [ratio_eq_of_le_sqrt_two_mul hN hh ha.1 ha.2, ratio_eq_of_le_sqrt_two_mul hN hh hb.1 hb.2]
  have : 3 * a ^ 2 < 3 * b ^ 2 := by
    have := pow_lt_pow_left₀ hab ha0.le (by norm_num : (2 : ℕ) ≠ 0); linarith
  have := div_lt_div_of_pos_left (by positivity : 0 < 2 * h ^ 2) (by positivity) this
  linarith

/-- The area ratio decreases strictly on `[√2 h, 2h]` (`h = 2^{-N}`, `N ≥ 1`). -/
theorem ratio_strictAntiOn {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h = (1 / 2 : ℝ) ^ N) :
    StrictAntiOn (fun r => 1 + extra r / r ^ 2) (Set.Icc (Real.sqrt 2 * h) (2 * h)) := by
  have hpos : 0 < h := by rw [hh]; positivity
  intro a ha b hb hab
  have ha0 : 0 < a := (by nlinarith [one_le_sqrt_two] : 0 < Real.sqrt 2 * h).trans_le ha.1
  simp only
  rw [ratio_eq_of_sqrt_two_mul_le hN hh ha.1 ha.2, ratio_eq_of_sqrt_two_mul_le hN hh hb.1 hb.2]
  have : 3 * a ^ 2 < 3 * b ^ 2 := by
    have := pow_lt_pow_left₀ hab ha0.le (by norm_num : (2 : ℕ) ≠ 0); linarith
  have := div_lt_div_of_pos_left (by positivity : 0 < 4 * h ^ 2) (by positivity) this
  linarith

/-- On `[h, 2h]` (`h = 2^{-N}`, `N ≥ 1`) the area ratio lies between `4/3` and `5/3`; these are
its values at `r = h` and `r = √2 h` (`ratio_at_height`, `ratio_at_sqrt_two_mul`), so together
with those two statements they are the exact minimum and maximum. -/
theorem ratio_mem_Icc {N : ℕ} (hN : 1 ≤ N) {h r : ℝ} (hh : h = (1 / 2 : ℝ) ^ N)
    (hhr : h ≤ r) (hr : r ≤ 2 * h) :
    1 + extra r / r ^ 2 ∈ Set.Icc (4 / 3 : ℝ) (5 / 3) := by
  have hpos : 0 < h := by rw [hh]; positivity
  have hr0 : 0 < r := hpos.trans_le hhr
  have hq : 2 * h ^ 2 / (3 * r ^ 2) = 2 / 3 * (h ^ 2 / r ^ 2) := by ring
  have hq' : 4 * h ^ 2 / (3 * r ^ 2) = 4 / 3 * (h ^ 2 / r ^ 2) := by ring
  rcases le_total r (Real.sqrt 2 * h) with hs | hs
  · have hr2 : r ^ 2 ≤ 2 * h ^ 2 := by
      rw [← sqrt_two_mul_sq]; exact pow_le_pow_left₀ hr0.le hs 2
    have h1 : h ^ 2 / r ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have h2 : 1 / 2 ≤ h ^ 2 / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [ratio_eq_of_le_sqrt_two_mul hN hh hhr hs, hq]
    constructor <;> linarith
  · have hr2 : 2 * h ^ 2 ≤ r ^ 2 := by
      rw [← sqrt_two_mul_sq]; exact pow_le_pow_left₀ (by nlinarith [one_le_sqrt_two]) hs 2
    have h1 : h ^ 2 / r ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1 / 4 ≤ h ^ 2 / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [ratio_eq_of_sqrt_two_mul_le hN hh hs hr, hq']
    constructor <;> linarith

/-- The extra area of the second example is nonnegative. -/
theorem extra_two_nonneg (r : ℝ) : 0 ≤ extra₂ r :=
  tsum_nonneg fun j => term_nonneg (by positivity) _

/-- **Small disks** (`#smaller`). With radii `h_j²`, for every `r > 0` the extra area divided by
`π` is at most `(16/15) r⁴`. Disks with `h_j ≥ r` miss the open ball. If `h = h_k` is the
largest height below `r`, the disks that meet the ball have areas at most
`π h⁴ (1 + 1/16 + 1/16² + ⋯) = (16/15) π h⁴ ≤ (16/15) π r⁴`. The page's `#small-plot`
fold-out states this for `0 < r ≤ 1`; the bound holds for every `r > 0`. -/
theorem extra_two_le {r : ℝ} (hr : 0 < r) : extra₂ r ≤ 16 / 15 * r ^ 4 := by
  have hex : ∃ j, ht j < r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    unfold ht; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, ht k < r ∧ ∀ j < k, r ≤ ht j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_lt.mp (Nat.find_min hex hj)⟩
  have hlow : ∀ j ∈ Finset.range k, min (ht j ^ 4) (max 0 (r ^ 2 - ht j ^ 2)) = 0 := by
    intro j hj
    have : r ^ 2 ≤ ht j ^ 2 := pow_le_pow_left₀ hr.le (hmin j (Finset.mem_range.mp hj)) 2
    rw [max_eq_left (by linarith : r ^ 2 - ht j ^ 2 ≤ 0),
      min_eq_right (by positivity : (0 : ℝ) ≤ ht j ^ 4)]
  have hsum := (summable_extra₂_terms r).sum_add_tsum_nat_add k
  rw [Finset.sum_eq_zero hlow, zero_add] at hsum
  have htail : ∑' i, min (ht (i + k) ^ 4) (max 0 (r ^ 2 - ht (i + k) ^ 2)) ≤
      ∑' i, ht (i + k) ^ 4 :=
    ((summable_nat_add_iff k).2 (summable_extra₂_terms r)).tsum_le_tsum
      (fun i => min_le_left _ _) ((summable_nat_add_iff k).2 summable_ht_pow_four)
  have hk4 : ht k ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (ht_pos k).le hk.le 4
  rw [extra₂, ← hsum]
  rw [tsum_ht_pow_four_nat_add] at htail
  linarith

/-- **The second ratio tends to one** (`#smaller`): `1 ≤ 1 + extra₂ r / r² ≤ 1 + (16/15) r²`
for `r > 0`, and the upper bound tends to `1`. -/
theorem tendsto_ratio_two :
    Filter.Tendsto (fun r => 1 + extra₂ r / r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hup : Tendsto (fun r : ℝ => 1 + 16 / 15 * r ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun r : ℝ => 1 + 16 / 15 * r ^ 2).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert this using 2
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun r hr => ?_
    have := div_nonneg (extra_two_nonneg r) (sq_nonneg r)
    linarith
  · refine eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_
    have h1 := extra_two_le hr
    have : extra₂ r / r ^ 2 ≤ 16 / 15 * r ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- The magnified bound of the `#tests` paragraph: after magnifying by `1/r`, the extra area in
a ball of radius `R` is at most `r⁻² (16/15) π (R r)⁴ = (16/15) π R⁴ r²` (algebra only). -/
theorem magnified_bound (R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (r ^ 2)⁻¹ * (16 / 15 * Real.pi * (R * r) ^ 4) = 16 / 15 * Real.pi * R ^ 4 * r ^ 2 := by
  field_simp

/-- **Rational planes** (`#rational-planes`): a plane at distance `d` with `0 ≤ d < r/2` from the
center of `B_r` cuts it in a disk of squared radius `r² - d² > (3/4) r²`. -/
theorem rational_plane_disk {d r : ℝ} (hd : 0 ≤ d) (hdr : d < r / 2) :
    3 / 4 * r ^ 2 < r ^ 2 - d ^ 2 := by
  nlinarith

end RicciFlow.MeasureTheory.StackedDiskRatios
