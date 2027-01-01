/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-! # The cubic cutoff, the collar and the projection Jacobian for counting sheets

Source: the lesson "Counting sheets above a plane",
`/geometric-measure-theory/sheet-count.html` (Chapter 11, §9): the section `#projection`
("Two ways to count the sheets in a fiber"), the figure `#count-collar` and the paragraph
`#compare-counts` right after the boxed statement `#theorem` (its proof, linked from the box).

Write a point as `x = (y, z)` with `y` in the limit plane `L` and `z` in `L^⊥`. Fix a fiber
with finitely many sheets in `‖z‖ ≤ 2`, at heights `z_i` with positive integer multiplicities
`k_i`. In the application the area formula gives this for almost every base point `y`
(applied to the closed cylinder with multiplicity, using `J ≤ 1` and finite mass); a vertical
segment can lie over one exceptional point, and the weighted count alone cannot exclude
infinitely many terms with weights tending to zero. The page compares two counts:

* the *integer count* `N(y) = ∑_{|z_i| ≤ 1} k_i` (the core uses heights with `|z| ≤ 1`,
  both endpoints included);
* the *cutoff count* `u(y) = ∑_{|z_i| < 2} k_i χ(|z_i|)`, where `χ` is a `C¹` cutoff equal to
  one for `|z| ≤ 1` and zero for `|z| ≥ 2`.

The page's picture uses, in the transition region `1 < |z| < 2`, the cubic
`p(s) = 1 - 3 s² + 2 s³` with `s = |z| - 1`. This file proves the following.

* `cubic` is `p`. Its derivative is `p'(s) = 6 s (s - 1)` (`hasDerivAt_cubic`), which vanishes
  at `s = 0` and `s = 1` (`deriv_cubic_zero_one`), and `0 ≤ p ≤ 1` on `[0, 1]`
  (`cubic_mem_Icc`; the proof uses `p = (1 - s)²(1 + 2s) = 1 - s²(3 - 2s)`).
* `cutoff` is the function `χ` of `t = |z|`: one for `t ≤ 1`, `p(t - 1)` for `1 < t < 2`, zero
  for `t ≥ 2`. Its derivative at every `t` is `6 (c - 1)(c - 2)` with `c = min (max t 1) 2`
  (`hasDerivAt_cutoff`); this is zero at `t = 1` and at `t = 2`, so the three pieces join with
  matching first derivatives, and `χ` is `C¹` on the whole line (`contDiff_cutoff`). Also
  `0 ≤ χ ≤ 1` (`cutoff_mem_Icc`).
* The collar bound of `#compare-counts`, pointwise: for every real `t`,
  `0 ≤ χ(t) - 1_{t ≤ 1} ≤ 1_{1 ≤ t ≤ 2}` (`cutoff_sub_indicator`). Summed over the finitely
  many sheets of one fiber, with heights `z_i` in any type with a norm and natural-number
  multiplicities `k_i`: `0 ≤ N ≤ u` and `u - N ≤ ∑_{1 ≤ |z_i| ≤ 2} k_i`, the multiplicity of
  the fiber inside the closed collar (`fiber_counts`). This is the fiberwise inequality behind
  `0 ≤ ∫_{D₂} (u_j - N_j) dy ≤ μ_j^*(C)`; the integrated form needs the rectifiable area formula
  and is not proved here.
* The widget of `#count-collar`: with sheets at heights `0` and `3/2`, the core count is `1` and
  the cutoff count is `3/2`; with sheets at heights `0` and `1`, both counts are `2`
  (`widget_counts`).
* The Jacobian identity of `#projection`: `(det B)² = det (B Bᵀ)` for a square real matrix
  (`det_sq_eq_det_mul_transpose`). If the columns of `Q : Matrix (m ⊕ k) m ℝ` span the plane
  `S` (rows indexed by horizontal `m` and vertical `k` coordinates), the horizontal block of
  `Q Qᵀ` is `B Bᵀ`, where `B` is the horizontal part of `Q` (`horizontal_block`), so
  `|det B| = √(det (horizontal block of Q Qᵀ))` (`abs_det_eq_sqrt_det_block`). When the columns
  of `Q` are orthonormal, `Q Qᵀ` is the matrix of the orthogonal projection `P_S` and `|det B|`
  is the absolute Jacobian `J(S)` of the projection `π|_S` (standard linear algebra, not proved
  here). The map `P ↦ √(det (horizontal block of P))` is continuous on all square matrices
  (`continuous_sqrt_det_block`), including where the rank drops.

Not proved here: the area formula, the weak convergence `u_j dy ⇀ θ dy` and the `L¹`
convergence `∫_{D₂} |u_j - N_j| → 0` of `#theorem`. The lesson `height-transfer.html` uses the
same integer count `N_j`; nothing from it is imported or restated here.
-/

namespace RicciFlow.MeasureTheory.SheetCutoffCollar

/-- The cubic transition `p(s) = 1 - 3 s² + 2 s³` of the page's picture, with `s = |z| - 1`
the height above the core. It falls from `p(0) = 1` to `p(1) = 0`. -/
def cubic (s : ℝ) : ℝ := 1 - 3 * s ^ 2 + 2 * s ^ 3

/-- The page's cutoff `χ`, as a function of `t = |z|`: equal to one on the core `t ≤ 1`, to
the cubic `p(t - 1)` on the transition region `1 < t < 2`, and to zero for `t ≥ 2`. -/
noncomputable def cutoff (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t < 2 then cubic (t - 1) else 0

/-- `p(0) = 1`: the cubic gives full weight at the edge of the core. -/
theorem cubic_zero : cubic 0 = 1 := by norm_num [cubic]

/-- `p(1) = 0`: the cubic gives no weight at the outer edge `|z| = 2`. -/
theorem cubic_one : cubic 1 = 0 := by norm_num [cubic]

/-- The factorization `p(s) = (1 - s)² (1 + 2 s)`, which shows `p ≥ 0` for `s ≥ -1/2`. -/
theorem cubic_eq_factor (s : ℝ) : cubic s = (1 - s) ^ 2 * (1 + 2 * s) := by
  unfold cubic; ring

/-- The form `p(s) = 1 - s² (3 - 2 s)`, which shows `p ≤ 1` for `s ≤ 3/2`. -/
theorem cubic_eq_one_sub (s : ℝ) : cubic s = 1 - s ^ 2 * (3 - 2 * s) := by
  unfold cubic; ring

/-- The derivative of the cubic: `p'(s) = -6 s + 6 s² = 6 s (s - 1)`. -/
theorem hasDerivAt_cubic (s : ℝ) : HasDerivAt cubic (6 * s * (s - 1)) s := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
  have h := ((h2.const_mul 3).const_sub 1).add (h3.const_mul 2)
  change HasDerivAt (fun x : ℝ => 1 - 3 * x ^ 2 + 2 * x ^ 3) _ s
  exact h.congr_deriv (by ring)

/-- The derivative of the cubic vanishes at both ends of the transition region:
`p'(0) = 0` and `p'(1) = 0`. This is what lets the cubic join the constants one and zero with
matching first derivatives. -/
theorem deriv_cubic_zero_one : deriv cubic 0 = 0 ∧ deriv cubic 1 = 0 :=
  ⟨by simpa using (hasDerivAt_cubic 0).deriv, by simpa using (hasDerivAt_cubic 1).deriv⟩

/-- On the transition interval `0 ≤ s ≤ 1` the cubic takes values in `[0, 1]`:
`p(s) = (1 - s)²(1 + 2s) ≥ 0` because `1 + 2s > 0`, and `p(s) = 1 - s²(3 - 2s) ≤ 1` because
`3 - 2s ≥ 1`. -/
theorem cubic_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : cubic s ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hs
  constructor
  · rw [cubic_eq_factor]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · rw [cubic_eq_one_sub]
    have := mul_nonneg (sq_nonneg s) (show (0 : ℝ) ≤ 3 - 2 * s by linarith)
    linarith

/-- On the core `t ≤ 1` the cutoff is one. -/
theorem cutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : cutoff t = 1 := by
  simp [cutoff, ht]

/-- Beyond the collar, `t ≥ 2`, the cutoff is zero. -/
theorem cutoff_of_two_le {t : ℝ} (ht : 2 ≤ t) : cutoff t = 0 := by
  have h1 : ¬t ≤ 1 := not_le.mpr (by linarith)
  have h2 : ¬t < 2 := not_lt.mpr ht
  simp [cutoff, h1, h2]

/-- In the open transition region `1 < t < 2` the cutoff is the cubic `p(t - 1)`. -/
theorem cutoff_of_mem_Ioo {t : ℝ} (h1 : 1 < t) (h2 : t < 2) : cutoff t = cubic (t - 1) := by
  simp [cutoff, not_le.mpr h1, h2]

/-- On the closed transition region `1 ≤ t ≤ 2` the cutoff is the cubic `p(t - 1)`; at the two
ends this uses `p(0) = 1` and `p(1) = 0`. -/
theorem cutoff_eq_cubic {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : cutoff t = cubic (t - 1) := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [cutoff_of_le_one le_rfl, sub_self, cubic_zero]
  rcases h2.eq_or_lt with rfl | h2
  · rw [cutoff_of_two_le le_rfl]
    norm_num [cubic_one]
  exact cutoff_of_mem_Ioo h1 h2

/-- A function with the same derivative from both sides: if `f` agrees with `g` on a left
neighborhood of `t` and with `h` on a right neighborhood (both including `t`), and `g` and `h`
both have derivative `d` at `t`, then `f` has derivative `d` at `t`. -/
theorem hasDerivAt_of_sides {f g h : ℝ → ℝ} {t d : ℝ} (hg : HasDerivAt g d t)
    (hh : HasDerivAt h d t) (hfg : f =ᶠ[nhdsWithin t (Set.Iic t)] g) (hgt : f t = g t)
    (hfh : f =ᶠ[nhdsWithin t (Set.Ici t)] h) (hht : f t = h t) : HasDerivAt f d t := by
  have h1 := (hg.hasDerivWithinAt (s := Set.Iic t)).congr_of_eventuallyEq hfg hgt
  have h2 := (hh.hasDerivWithinAt (s := Set.Ici t)).congr_of_eventuallyEq hfh hht
  have h3 := h1.union h2
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3

/-- The derivative of the shifted cubic `t ↦ p(t - 1)` is `6 (t - 1)(t - 2)`. -/
theorem hasDerivAt_cubic_sub_one (x : ℝ) :
    HasDerivAt (fun y => cubic (y - 1)) (6 * (x - 1) * (x - 2)) x :=
  (HasDerivAt.comp_sub_const x 1 (hasDerivAt_cubic (x - 1))).congr_deriv (by ring)

/-- The derivative of the cutoff at every point. With `c = min (max t 1) 2` (the point `t`
clamped to the transition interval `[1, 2]`), `χ'(t) = 6 (c - 1)(c - 2)`. This is `0` for
`t ≤ 1` and for `t ≥ 2`, and `6 (t - 1)(t - 2) = p'(t - 1)` for `1 ≤ t ≤ 2`. At `t = 1` and
`t = 2` the one-sided derivatives are both zero, because `p'(0) = p'(1) = 0`. -/
theorem hasDerivAt_cutoff (t : ℝ) :
    HasDerivAt cutoff (6 * (min (max t 1) 2 - 1) * (min (max t 1) 2 - 2)) t := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hD : min (max t 1) 2 = 1 := by
      rw [max_eq_right h.le, min_eq_left (by norm_num)]
    have key : HasDerivAt cutoff 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds h] with x hx
        exact cutoff_of_le_one (le_of_lt hx))
    rw [hD]
    exact key.congr_deriv (by norm_num)
  · have hD : min (max (1 : ℝ) 1) 2 = 1 := by
      rw [max_self, min_eq_left (by norm_num)]
    rw [hD]
    refine hasDerivAt_of_sides (g := fun _ => (1 : ℝ)) (h := fun y => cubic (y - 1))
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_deriv (by norm_num))
      ((hasDerivAt_cubic_sub_one 1).congr_deriv (by norm_num))
      ?_ (cutoff_of_le_one le_rfl) ?_ (cutoff_eq_cubic le_rfl (by norm_num))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact cutoff_of_le_one hx
    · filter_upwards [Ico_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with x hx
      exact cutoff_eq_cubic hx.1 hx.2.le
  rcases lt_trichotomy t 2 with h2 | rfl | h2
  · have hD : min (max t 1) 2 = t := by
      rw [max_eq_left h.le, min_eq_left h2.le]
    have key : HasDerivAt cutoff (6 * (t - 1) * (t - 2)) t :=
      (hasDerivAt_cubic_sub_one t).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds h h2] with x hx
        exact cutoff_of_mem_Ioo hx.1 hx.2)
    rw [hD]
    exact key
  · have hD : min (max (2 : ℝ) 1) 2 = 2 := by
      rw [max_eq_left (by norm_num), min_self]
    rw [hD]
    refine hasDerivAt_of_sides (g := fun y => cubic (y - 1)) (h := fun _ => (0 : ℝ))
      ((hasDerivAt_cubic_sub_one 2).congr_deriv (by norm_num))
      ((hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_deriv (by norm_num))
      ?_ (cutoff_eq_cubic (by norm_num) le_rfl) ?_ (cutoff_of_two_le le_rfl)
    · filter_upwards [Ioc_mem_nhdsLE (by norm_num : (1 : ℝ) < 2)] with x hx
      exact cutoff_eq_cubic hx.1.le hx.2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact cutoff_of_two_le hx
  · have hD : min (max t 1) 2 = 2 := by
      rw [max_eq_left (by linarith), min_eq_right h2.le]
    have key : HasDerivAt cutoff 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds h2] with x hx
        exact cutoff_of_two_le (le_of_lt hx))
    rw [hD]
    exact key.congr_deriv (by norm_num)

/-- The cutoff is `C¹` on the whole real line: it is differentiable everywhere
(`hasDerivAt_cutoff`) and its derivative `6 (c - 1)(c - 2)`, with `c = min (max t 1) 2`, is
continuous. -/
theorem contDiff_cutoff : ContDiff ℝ 1 cutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_cutoff t).differentiableAt, ?_⟩
  have hderiv : deriv cutoff = fun t => 6 * (min (max t 1) 2 - 1) * (min (max t 1) 2 - 2) :=
    funext fun t => (hasDerivAt_cutoff t).deriv
  have hm : Continuous fun t : ℝ => min (max t 1) 2 :=
    (continuous_id.max continuous_const).min continuous_const
  rw [hderiv]
  exact (continuous_const.mul (hm.sub continuous_const)).mul (hm.sub continuous_const)

/-- The cutoff takes values in `[0, 1]`: it is one on the core, zero beyond the collar, and in
the transition region it is the cubic on `[0, 1]` (`cubic_mem_Icc`). -/
theorem cutoff_mem_Icc (t : ℝ) : cutoff t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt t 1 with h1 | h1
  · rw [cutoff_of_le_one h1]
    exact ⟨zero_le_one, le_rfl⟩
  rcases lt_or_ge t 2 with h2 | h2
  · rw [cutoff_of_mem_Ioo h1 h2]
    exact cubic_mem_Icc ⟨by linarith, by linarith⟩
  · rw [cutoff_of_two_le h2]
    exact ⟨le_rfl, zero_le_one⟩

/-- The collar bound, pointwise (`#compare-counts`). For every real `t`, the difference between
the cutoff and the indicator of the core `t ≤ 1` lies between zero and the indicator of the
closed collar `1 ≤ t ≤ 2`. It vanishes on the core (where `χ = 1`), and beyond the collar
(where `χ = 0`); in between it is `χ(t) ∈ [0, 1]`. -/
theorem cutoff_sub_indicator (t : ℝ) :
    0 ≤ cutoff t - Set.indicator (Set.Iic (1 : ℝ)) (1 : ℝ → ℝ) t ∧
      cutoff t - Set.indicator (Set.Iic (1 : ℝ)) (1 : ℝ → ℝ) t ≤
        Set.indicator (Set.Icc (1 : ℝ) 2) (1 : ℝ → ℝ) t := by
  obtain ⟨h0, h1⟩ := cutoff_mem_Icc t
  simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Icc, Pi.one_apply]
  split_ifs with ha hb hb
  · rw [cutoff_of_le_one ha]
    norm_num
  · rw [cutoff_of_le_one ha]
    norm_num
  · exact ⟨by linarith, by linarith⟩
  · have h2 : 2 ≤ t := by
      by_contra h
      exact hb ⟨(not_le.mp ha).le, (not_le.mp h).le⟩
    rw [cutoff_of_two_le h2]
    norm_num

/-- One sheet's contribution to the counts. For a multiplicity `c ≥ 0` at height `x = |z|`:
the core term `c · 1_{x ≤ 1}` is at most the cutoff term `c χ(x) 1_{x < 2}`, and their
difference is at most the collar term `c · 1_{1 ≤ x ≤ 2}`. -/
theorem term_bounds {c x : ℝ} (hc : 0 ≤ c) :
    (if x ≤ 1 then c else 0) ≤ (if x < 2 then c * cutoff x else 0) ∧
      (if x < 2 then c * cutoff x else 0) - (if x ≤ 1 then c else 0) ≤
        (if 1 ≤ x ∧ x ≤ 2 then c else 0) := by
  obtain ⟨h0, h1⟩ := cutoff_mem_Icc x
  have hcut := mul_le_mul_of_nonneg_left h1 hc
  by_cases ha : x ≤ 1
  · have hb : x < 2 := by linarith
    rw [cutoff_of_le_one ha, ite_eq_left_of_eq_true _ _ (eq_true ha),
      ite_eq_left_of_eq_true _ _ (eq_true hb), mul_one, sub_self]
    refine ⟨le_rfl, ?_⟩
    split_ifs <;> linarith
  by_cases hb : x < 2
  · have hd : 1 ≤ x ∧ x ≤ 2 := ⟨by linarith [not_le.mp ha], hb.le⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_left_of_eq_true _ _ (eq_true hb),
      ite_eq_left_of_eq_true _ _ (eq_true hd), sub_zero]
    exact ⟨mul_nonneg hc h0, by linarith⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false hb),
      sub_zero]
    refine ⟨le_rfl, ?_⟩
    split_ifs <;> linarith

/-- The two counts in one fiber (`#projection`, `#compare-counts`). The sheets meeting the
fiber are indexed by a finite set `s`; sheet `i` lies at height `z i` (in any type with a norm)
with multiplicity `k i`. The integer count `N = ∑_{‖z i‖ ≤ 1} k i` and the cutoff count
`u = ∑_{‖z i‖ < 2} k i χ(‖z i‖)` satisfy `0 ≤ N ≤ u`, and `u - N` is at most the multiplicity
`∑_{1 ≤ ‖z i‖ ≤ 2} k i` of the fiber inside the closed collar. Only `k i ≥ 0` is used. -/
theorem fiber_counts {ι E : Type*} [Norm E] (s : Finset ι) (k : ι → ℕ) (z : ι → E) :
    0 ≤ (∑ i ∈ s with ‖z i‖ ≤ 1, (k i : ℝ)) ∧
      (∑ i ∈ s with ‖z i‖ ≤ 1, (k i : ℝ)) ≤
        (∑ i ∈ s with ‖z i‖ < 2, (k i : ℝ) * cutoff ‖z i‖) ∧
      (∑ i ∈ s with ‖z i‖ < 2, (k i : ℝ) * cutoff ‖z i‖) -
          (∑ i ∈ s with ‖z i‖ ≤ 1, (k i : ℝ)) ≤
        (∑ i ∈ s with 1 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 2, (k i : ℝ)) := by
  simp only [Finset.sum_filter]
  refine ⟨Finset.sum_nonneg fun i _ => ?_,
    Finset.sum_le_sum fun i _ => (term_bounds (Nat.cast_nonneg (k i))).1, ?_⟩
  · split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (term_bounds (Nat.cast_nonneg (k i))).2

/-- The widget of `#count-collar`: one sheet at height `0` and a second at height `h`, each of
multiplicity one. At `h = 3/2` the core count is `1` and the cutoff count is
`1 + χ(3/2) = 1 + p(1/2) = 3/2`. At `h = 1` both counts are `2`. -/
theorem widget_counts :
    Set.indicator (Set.Iic (1 : ℝ)) (1 : ℝ → ℝ) 0 +
        Set.indicator (Set.Iic (1 : ℝ)) (1 : ℝ → ℝ) (3 / 2) = 1 ∧
      cutoff 0 + cutoff (3 / 2) = 3 / 2 ∧
      Set.indicator (Set.Iic (1 : ℝ)) (1 : ℝ → ℝ) 0 +
          Set.indicator (Set.Iic (1 : ℝ)) (1 : ℝ → ℝ) 1 = 2 ∧
      cutoff 0 + cutoff 1 = 2 := by
  have h32 : cutoff (3 / 2) = 1 / 2 := by
    rw [cutoff_of_mem_Ioo (by norm_num) (by norm_num)]
    norm_num [cubic]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Set.indicator_apply]
  · rw [cutoff_of_le_one (t := 0) (by norm_num), h32]
    norm_num
  · norm_num [Set.indicator_apply]
  · rw [cutoff_of_le_one (t := 0) (by norm_num), cutoff_of_le_one le_rfl]
    norm_num

/-- The Jacobian identity `J(S)² = (det B)² = det (B Bᵀ)` of `#projection`, for any square real
matrix `B`: `det (B Bᵀ) = det B · det Bᵀ = (det B)²`. -/
theorem det_sq_eq_det_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) : B.det ^ 2 = (B * B.transpose).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

/-- The horizontal block of `Q Qᵀ`. Let the rows of `Q` be indexed by horizontal coordinates
`m` and vertical coordinates `k`, and let `B` be the horizontal part of `Q` (its rows indexed by
`m`). Then the horizontal block of `Q Qᵀ` is `B Bᵀ`. When the columns of `Q` are an orthonormal
basis of an `m`-plane `S`, `Q Qᵀ` is the matrix of `P_S` (not proved here). -/
theorem horizontal_block {m k : Type*} [Fintype m] (Q : Matrix (m ⊕ k) m ℝ) :
    (Q * Q.transpose).submatrix Sum.inl Sum.inl =
      Q.submatrix Sum.inl id * (Q.submatrix Sum.inl id).transpose := by
  ext a b
  simp [Matrix.mul_apply]

/-- The absolute Jacobian from the horizontal block: `|det B|` is the square root of the
determinant of the horizontal block of `Q Qᵀ`, with `B` the horizontal part of `Q`. -/
theorem abs_det_eq_sqrt_det_block {m k : Type*} [Fintype m] [DecidableEq m]
    (Q : Matrix (m ⊕ k) m ℝ) :
    |(Q.submatrix Sum.inl id).det| =
      Real.sqrt ((Q * Q.transpose).submatrix Sum.inl Sum.inl).det := by
  rw [horizontal_block, ← det_sq_eq_det_mul_transpose, Real.sqrt_sq_eq_abs]

/-- Continuity in the projection entries: the map sending a square matrix `P` (rows and columns
indexed by horizontal `m` and vertical `k` coordinates) to `√(det (horizontal block of P))` is
continuous, with no rank assumption. By `abs_det_eq_sqrt_det_block` this is `|det B|` at
`P = Q Qᵀ`. -/
theorem continuous_sqrt_det_block {m k : Type*} [Fintype m] [DecidableEq m] :
    Continuous fun P : Matrix (m ⊕ k) (m ⊕ k) ℝ => Real.sqrt (P.submatrix Sum.inl Sum.inl).det :=
  Real.continuous_sqrt.comp (continuous_id.matrix_submatrix Sum.inl Sum.inl).matrix_det

end RicciFlow.MeasureTheory.SheetCutoffCollar
