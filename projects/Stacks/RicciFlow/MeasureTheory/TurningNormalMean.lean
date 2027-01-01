/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Mean outward normals: disk, corner and a turning boundary

Source: Geometric Measure Theory, Chapter 5 §7, "The reduced boundary and its density bounds",
page `/geometric-measure-theory/reduced.html`. The mean outward normal of a set of locally
finite perimeter at `p` is `m(p, r) = μ(B_r(p))⁻¹ ∫_{B_r(p)} ν dμ`, where `μ` is the perimeter
measure and `ν` the outward unit normal. A point is in the reduced boundary when `m(p, r)`
converges, as `r ↓ 0`, to a vector of length one. This file checks the one-variable calculus
behind the page's explicit examples.

**Disk and corner** (fold-out `#values` inside section `#compare`, figure `#average-normal`).
For the unit disk centred at `(0, -1)`, the boundary point `(sin s, cos s - 1)` has outward
normal `(sin s, cos s)` and distance `2 |sin (s / 2)|` from the origin (this distance formula is
not proved here). For `0 < r < 2` and `|s| ≤ π`, `2 |sin (s / 2)| < r` holds exactly when
`|s| < α = 2 arcsin (r / 2)` (`disk_visible_arc_iff`), and for `α > 0` the arc-length average
of the normal over `|s| < α` is `(0, sin α / α)` (`disk_mean_normal`). For the corner
`y < -|x|` the two rays of length `r` carry normals `(±1, 1) / √2` and average to
`(0, 1 / √2)` (`corner_mean_normal`).

**A turning boundary** (fold-outs `#turning` and `#half-turn`, paragraph `#rotating-mean`
inside `#turning`). Put `b(s) = log (1 / s)` (`bb`) and `θ(s) = log log (1 / s)` (`theta`) for
`0 < s < 1`, and `e(s) = (cos θ(s), sin θ(s))`. The page's set is
`E = {x : 0 < |x| < 1, x · e(|x|) < 0}`. Its two boundary arms `x_±(s) = ± s J e(s)` (with `J` the
quarter turn) have unit normal times speed equal to `e - J e / b = (cos θ + sin θ / b,
sin θ - cos θ / b)`. This file proves:
* `s θ'(s) = -1 / b(s)` for `0 < s < 1` (`hasDerivAt_theta`);
* `e - J e / b` is the derivative of `s e(s)` for `0 < s < 1` (`hasDerivAt_arm`), and its
  squared length is `1 + b⁻²` (`arm_speed_sq`);
* the integral of `e - J e / b` over `(0, r)` is `r e(r)` for `0 < r < 1` (`arm_flux`);
* with `perim r = 2 ∫_0^r √(1 + b(s)⁻²) ds`, the bounds `2 r ≤ perim r ≤ 2 r √(1 + b(r)⁻²)`
  (`perim_bounds`), so `1 / √(1 + b(r)⁻²) ≤ 2 r / perim r ≤ 1` (`meanLength_bounds`), and
  `2 r / perim r → 1` as `r ↓ 0` (`tendsto_meanLength`); the vector
  `2 (∫_0^r (e - J e / b)) / perim r` has squared length `(2 r / perim r)²` for `0 < r < 1`
  (`meanNormal_sq`);
* at the radii `exp (-exp (2πj))` and `exp (-exp ((2j + 1)π))`, which tend to `0` through
  positive values, `e = (1, 0)` and `e = (-1, 0)` respectively (`turning_radii`,
  `tendsto_turning_radii`);
* for `y > 0`, `0 < r < 1` and `r y < 1`,
  `θ(r y) - θ(r) = log (1 + log (1 / y) / log (1 / r))`; for fixed `y > 0` this tends to `0` as
  `r ↓ 0` (`theta_mul_sub`, `tendsto_theta_mul_sub`).

Not proved here: that the perimeter measure of `E` in `B_r` is arc length on the two arms (no
mass at the origin), that the outward unit normal there is `(e - J e / b) / √(1 + b⁻²)`, the
polar-coordinate volume `|E ∩ B_r| = π r² / 2`, and the reduced-boundary theory itself. These
results only supply the explicit integrals and limits; the identification of `perim r` with
`μ(B_r)` and of `2 ∫_0^r (e - J e / b)` with `∫_{B_r} ν dμ` is the page's argument.

Junk values: Lean sets `1 / 0 = 0`, `log 0 = 0` and `0 ^ (-2 : ℤ) = 0`, so `bb 0 = 0`,
`theta 0 = 0` and every integrand above has a value at `s = 0`. The integrals do not depend
on the value at that single point, but the two proofs treat it differently. `arm_flux` uses
the derivative only for `s > 0` and the continuity of `s ↦ s e(s)` at `0` (where it equals
`0`, since its length is at most `s`). `perim_bounds` compares integrands on the closed
interval with `intervalIntegral.integral_mono_on`, and `speed_le` evaluates `bb 0 = 0`, so the
speed expression is `1` at `s = 0`; the pointwise comparison would fail for an arbitrarily
large replacement value there.

The page's example is relative to the open unit disk: the length formula is used for
`0 < r < 1`, and the mean normal is defined at points `p` in the support of the perimeter
measure. Near `s = 1` the speed `√(1 + b(s)⁻²)` grows like `1 / (1 - s)`, since
`b(s) = log (1 / s) ~ 1 - s`.
-/

namespace RicciFlow.MeasureTheory.TurningNormalMean

open Real Filter Topology Set
open _root_.MeasureTheory

/-- The logarithmic scale `b(s) = log (1 / s)`; it is positive for `0 < s < 1`, decreases in
`s`, and tends to `+∞` as `s ↓ 0`. (Junk value: `bb 0 = log 0 = 0`.) -/
noncomputable def bb (s : ℝ) : ℝ := Real.log (1 / s)

/-- The turning angle `θ(s) = log log (1 / s)`, measured counterclockwise from the positive
horizontal axis, of the unit vector `e(s) = (cos θ(s), sin θ(s))` at distance `s` from the
origin. It increases to `+∞` as `s ↓ 0`, so `e` turns infinitely often. -/
noncomputable def theta (s : ℝ) : ℝ := Real.log (Real.log (1 / s))

/-- `perim r = 2 ∫_0^r √(1 + b(s)⁻²) ds`, the total length of the two boundary arms
`x_±(s) = ± s J e(s)`, `0 < s < r`, each of speed `√(1 + b(s)⁻²)`. The page identifies it with
the perimeter measure `μ(B_r)`; that identification is not proved here. -/
noncomputable def perim (r : ℝ) : ℝ := 2 * ∫ s in (0 : ℝ)..r, √(1 + bb s ^ (-2 : ℤ))

lemma zpow_neg_two_eq (x : ℝ) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [zpow_neg, zpow_two, sq]

lemma bb_eq (s : ℝ) : bb s = -Real.log s := by
  rw [bb, one_div, Real.log_inv]

lemma bb_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < bb s := by
  rw [bb_eq]; linarith [Real.log_neg hs0 hs1]

lemma bb_anti {s r : ℝ} (hs0 : 0 < s) (hsr : s ≤ r) : bb r ≤ bb s := by
  rw [bb_eq, bb_eq]; linarith [Real.log_le_log hs0 hsr]

/-- `b(s) = log (1 / s) → +∞` as `s ↓ 0`. -/
lemma tendsto_bb : Tendsto bb (𝓝[>] 0) atTop := by
  have : bb = fun s => -Real.log s := funext bb_eq
  rw [this]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- **Disk average** (`#values`). For `α > 0`, the average of the outward normal
`(sin s, cos s)` over the arc `-α < s < α` of the unit circle is `(0, sin α / α)`: the
horizontal component cancels by symmetry and the vertical one is `2 sin α / (2 α)`. -/
theorem disk_mean_normal {α : ℝ} (hα : 0 < α) :
    (1 / (2 * α)) * (∫ s in (-α)..α, Real.sin s) = 0 ∧
      (1 / (2 * α)) * (∫ s in (-α)..α, Real.cos s) = Real.sin α / α := by
  rw [integral_sin, integral_cos, Real.cos_neg, Real.sin_neg]
  refine ⟨by simp, ?_⟩
  field_simp
  ring

/-- **Visible arc of the disk** (`#values`). The boundary point `(sin s, cos s - 1)` of the unit
disk centred at `(0, -1)` lies at distance `2 |sin (s / 2)|` from the origin (not proved here).
For `0 < r < 2` and `|s| ≤ π`, `2 |sin (s / 2)| < r` holds exactly when
`|s| < α = 2 arcsin (r / 2)`. The bound `|s| ≤ π` puts `|s| / 2` in `[0, π / 2]`, where `sin`
is increasing; `r < 2` puts `r / 2` in the domain of `arcsin`. -/
theorem disk_visible_arc_iff {r s : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hs : |s| ≤ π) :
    2 * |Real.sin (s / 2)| < r ↔ |s| < 2 * Real.arcsin (r / 2) := by
  have habs : |s / 2| = |s| / 2 := by rw [abs_div, abs_two]
  have hs2 : |s / 2| ≤ π := by rw [habs]; linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hs2, habs]
  have hx : |s| / 2 ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [abs_nonneg s, Real.pi_pos], by linarith⟩
  have hy : r / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have key := Real.lt_arcsin_iff_sin_lt hx hy
  constructor
  · intro h; linarith [key.mpr (by linarith)]
  · intro h; linarith [key.mp (by linarith)]

/-- **Corner average** (`#values`). Each ray of the corner `y < -|x|` meets `B_r(0)` in length
`r`; the normals are `(1, 1) / √2` and `(-1, 1) / √2`. The length-weighted average has
horizontal component `0` and vertical component `1 / √2`, for every `r > 0`. -/
theorem corner_mean_normal {r : ℝ} (hr : 0 < r) :
    (r * (1 / √2) + r * (-1 / √2)) / (r + r) = 0 ∧
      (r * (1 / √2) + r * (1 / √2)) / (r + r) = 1 / √2 := by
  refine ⟨by rw [show r * (1 / √2) + r * (-1 / √2) = 0 by ring, zero_div], ?_⟩
  rw [div_eq_iff (add_pos hr hr).ne']
  ring

/-- `b'(s) = -1 / s` for `s > 0`. -/
lemma hasDerivAt_bb {s : ℝ} (hs0 : 0 < s) : HasDerivAt bb (-1 / s) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(s ^ 2)⁻¹) s := by
    simpa only [one_div] using hasDerivAt_inv hs0.ne'
  have h2 : HasDerivAt bb (-(s ^ 2)⁻¹ / (1 / s)) s := h1.log (by positivity)
  exact h2.congr_deriv (by field_simp)

/-- **Angle derivative** (`#rotating-mean`). For `0 < s < 1`,
`θ'(s) = -1 / (s b(s))`, that is `s θ'(s) = -1 / b(s)`. Here `s < 1` gives `b(s) > 0`, so the
outer logarithm is differentiable. -/
theorem hasDerivAt_theta {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt theta (-1 / (s * bb s)) s := by
  have h : HasDerivAt theta (-1 / s / bb s) s := (hasDerivAt_bb hs0).log (bb_pos hs0 hs1).ne'
  exact h.congr_deriv (by rw [div_div])

/-- **The arms' derivative** (`#rotating-mean`). For `0 < s < 1`, the derivative of `s e(s)`
is `e - J e / b`, written in components: `d/ds (s cos θ) = cos θ + sin θ / b` and
`d/ds (s sin θ) = sin θ - cos θ / b`. This is the page's identity
`ν(x_±(s)) |x_±'(s)| = d/ds (s e(s))`. -/
theorem hasDerivAt_arm {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun t => t * Real.cos (theta t))
        (Real.cos (theta s) + Real.sin (theta s) / bb s) s ∧
      HasDerivAt (fun t => t * Real.sin (theta t))
        (Real.sin (theta s) - Real.cos (theta s) / bb s) s := by
  have hθ := hasDerivAt_theta hs0 hs1
  have hb := (bb_pos hs0 hs1).ne'
  constructor
  · convert (hasDerivAt_id' s).mul hθ.cos using 1
    field_simp
  · convert (hasDerivAt_id' s).mul hθ.sin using 1
    field_simp
    ring

/-- **Speed of the arms** (`#rotating-mean`). `|e - J e / b|² = 1 + b⁻²`, the square of the
speed `|x_±'(s)|`. The identity is algebraic and holds for every real `s` (including the junk
case `b(s) = 0`, where both sides equal `1`). -/
theorem arm_speed_sq (s : ℝ) :
    (Real.cos (theta s) + Real.sin (theta s) / bb s) ^ 2 +
        (Real.sin (theta s) - Real.cos (theta s) / bb s) ^ 2 = 1 + bb s ^ (-2 : ℤ) := by
  have h := Real.sin_sq_add_cos_sq (theta s)
  rw [zpow_neg_two_eq]
  rcases eq_or_ne (bb s) 0 with hb | hb
  · rw [hb]; simp
  · rw [show (Real.cos (theta s) + Real.sin (theta s) / bb s) ^ 2 +
        (Real.sin (theta s) - Real.cos (theta s) / bb s) ^ 2 =
        (Real.sin (theta s) ^ 2 + Real.cos (theta s) ^ 2) * (1 + (bb s ^ 2)⁻¹) by
          field_simp; ring, h, one_mul]

/-- `|x / b(s)| ≤ 1 / b(r)` for `|x| ≤ 1` and `0 < s ≤ r < 1`. -/
lemma abs_div_bb_le {r s x : ℝ} (hs0 : 0 < s) (hsr : s ≤ r) (hr1 : r < 1) (hx : |x| ≤ 1) :
    |x / bb s| ≤ 1 / bb r := by
  have hb := bb_pos hs0 (hsr.trans_lt hr1)
  have hbr := bb_pos (hs0.trans_le hsr) hr1
  rw [abs_div, abs_of_pos hb]
  calc |x| / bb s ≤ 1 / bb s := by gcongr
    _ ≤ 1 / bb r := one_div_le_one_div_of_le hbr (bb_anti hs0 hsr)

/-- A measurable function bounded on `(0, r]` is interval integrable on `[0, r]`; its value at
`0` plays no role. -/
lemma intervalIntegrable_of_bound {g : ℝ → ℝ} {r M : ℝ} (hr : 0 ≤ r) (hg : Measurable g)
    (hM : ∀ s ∈ Ioc 0 r, |g s| ≤ M) : IntervalIntegrable g volume 0 r := by
  refine (intervalIntegrable_const (c := M)).mono_fun hg.aestronglyMeasurable ?_
  rw [uIoc_of_le hr]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM s hs).trans (le_abs_self M)

/-- Fundamental theorem of calculus on `[0, r]` for `F` with `|F t| ≤ |t|` (so `F` is continuous
at `0` with `F 0 = 0`), derivative `f` on `(0, 1)`, and `f` measurable and bounded on `(0, r]`. -/
lemma integral_of_arm {F f : ℝ → ℝ} {r M : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hF0 : ∀ t, |F t| ≤ |t|) (hF : ∀ s, 0 < s → s < 1 → HasDerivAt F (f s) s)
    (hf : Measurable f) (hM : ∀ s ∈ Ioc 0 r, |f s| ≤ M) :
    (∫ s in (0 : ℝ)..r, f s) = F r := by
  have hFz : F 0 = 0 := abs_nonpos_iff.mp (by simpa using hF0 0)
  have hcont : ContinuousOn F (Icc 0 r) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      apply ContinuousAt.continuousWithinAt
      have : Tendsto F (𝓝 0) (𝓝 0) :=
        squeeze_zero_norm (fun s => by simpa only [Real.norm_eq_abs] using hF0 s)
          tendsto_norm_zero
      rw [ContinuousAt, hFz]
      exact this
    · exact (hF t h (ht.2.trans_lt hr1)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0.le hcont
    (fun s hs => hF s hs.1 (hs.2.trans hr1)) (intervalIntegrable_of_bound hr0.le hf hM), hFz,
    sub_zero]

/-- **Flux of each arm** (`#rotating-mean`). For `0 < r < 1`,
`∫_0^r (e - J e / b) ds = r e(r)`, in components `r cos θ(r)` and `r sin θ(r)`. The primitive
`s e(s)` has length `s`, so it tends to `0` at `s = 0` although `e` keeps turning; the integrand
is bounded by `1 + 1 / b(r)` on `(0, r]` because `b(s) ≥ b(r) > 0` there. The junk value of the
integrand at `s = 0` does not matter. -/
theorem arm_flux {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ s in (0 : ℝ)..r, (Real.cos (theta s) + Real.sin (theta s) / bb s)) =
        r * Real.cos (theta r) ∧
      (∫ s in (0 : ℝ)..r, (Real.sin (theta s) - Real.cos (theta s) / bb s)) =
        r * Real.sin (theta r) := by
  constructor
  · refine integral_of_arm (M := 1 + 1 / bb r) hr0 hr1 (fun t => ?_)
      (fun s h0 h1 => (hasDerivAt_arm h0 h1).1) (by unfold theta bb; fun_prop) (fun s hs => ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_cos_le_one _)
    · exact (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _)
        (abs_div_bb_le hs.1 hs.2 hr1 (Real.abs_sin_le_one _)))
  · refine integral_of_arm (M := 1 + 1 / bb r) hr0 hr1 (fun t => ?_)
      (fun s h0 h1 => (hasDerivAt_arm h0 h1).2) (by unfold theta bb; fun_prop) (fun s hs => ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)
    · rw [sub_eq_add_neg, ← neg_div]
      exact (abs_add_le _ _).trans (add_le_add (Real.abs_sin_le_one _)
        (abs_div_bb_le hs.1 hs.2 hr1 (by rw [abs_neg]; exact Real.abs_cos_le_one _)))

/-- **Length of the mean normal** (`#rotating-mean`). For `0 < r < 1`, the vector
`2 (∫_0^r (e - J e / b)) / perim r` (both arms, divided by their total length) equals
`(2 r / perim r) e(r)` by `arm_flux`, so its squared length is `(2 r / perim r)²`. -/
theorem meanNormal_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * (∫ s in (0 : ℝ)..r, (Real.cos (theta s) + Real.sin (theta s) / bb s)) / perim r) ^ 2 +
        (2 * (∫ s in (0 : ℝ)..r, (Real.sin (theta s) - Real.cos (theta s) / bb s)) /
          perim r) ^ 2 = (2 * r / perim r) ^ 2 := by
  obtain ⟨h1, h2⟩ := arm_flux hr0 hr1
  rw [h1, h2, div_pow, div_pow, div_pow, ← add_div]
  congr 1
  linear_combination (2 * r) ^ 2 * Real.cos_sq_add_sin_sq (theta r)

lemma one_le_speed (s : ℝ) : 1 ≤ √(1 + bb s ^ (-2 : ℤ)) :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by rw [zpow_neg_two_eq]; positivity))

lemma speed_le {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s ≤ r) (hr1 : r < 1) :
    √(1 + bb s ^ (-2 : ℤ)) ≤ √(1 + bb r ^ (-2 : ℤ)) := by
  apply Real.sqrt_le_sqrt
  rw [zpow_neg_two_eq, zpow_neg_two_eq]
  rcases eq_or_lt_of_le hs0 with h | h
  · subst h
    have h0 : bb 0 = 0 := by simp [bb]
    have := inv_nonneg.mpr (sq_nonneg (bb r))
    rw [h0, zero_pow two_ne_zero, inv_zero, add_zero]
    linarith
  · have hbr := bb_pos (h.trans_le hsr) hr1
    gcongr
    exact bb_anti h hsr

lemma intervalIntegrable_speed {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntervalIntegrable (fun s => √(1 + bb s ^ (-2 : ℤ))) volume 0 r := by
  refine intervalIntegrable_of_bound (M := √(1 + bb r ^ (-2 : ℤ))) hr0.le ?_ fun s hs => ?_
  · simp_rw [zpow_neg_two_eq]
    unfold bb
    fun_prop
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact speed_le hs.1.le hs.2 hr1

/-- **Length bounds** (`#rotating-mean`). For `0 < r < 1`,
`2 r ≤ perim r ≤ 2 r √(1 + b(r)⁻²)`. The lower bound uses speed `≥ 1`; the upper bound uses
`b(s) ≥ b(r) > 0` for `0 < s ≤ r`, so `b(s)⁻² ≤ b(r)⁻²`. -/
theorem perim_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * r ≤ perim r ∧ perim r ≤ 2 * r * √(1 + bb r ^ (-2 : ℤ)) := by
  have hint := intervalIntegrable_speed hr0 hr1
  have h1 : (∫ _ in (0 : ℝ)..r, (1 : ℝ)) ≤ ∫ s in (0 : ℝ)..r, √(1 + bb s ^ (-2 : ℤ)) :=
    intervalIntegral.integral_mono_on hr0.le intervalIntegrable_const hint
      (fun s _ => one_le_speed s)
  have h2 : (∫ s in (0 : ℝ)..r, √(1 + bb s ^ (-2 : ℤ))) ≤
      ∫ _ in (0 : ℝ)..r, √(1 + bb r ^ (-2 : ℤ)) :=
    intervalIntegral.integral_mono_on hr0.le hint intervalIntegrable_const
      (fun s hs => speed_le hs.1 hs.2 hr1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1 h2
  unfold perim
  constructor <;> linarith

/-- **Mean length bounds** (`#rotating-mean`). For `0 < r < 1`,
`1 / √(1 + b(r)⁻²) ≤ 2 r / perim r ≤ 1`, by dividing `perim_bounds` by `perim r > 0`. -/
theorem meanLength_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 / √(1 + bb r ^ (-2 : ℤ)) ≤ 2 * r / perim r ∧ 2 * r / perim r ≤ 1 := by
  obtain ⟨h1, h2⟩ := perim_bounds hr0 hr1
  have hP : 0 < perim r := by linarith
  have hC : 0 < √(1 + bb r ^ (-2 : ℤ)) :=
    Real.sqrt_pos.mpr (by rw [zpow_neg_two_eq]; positivity)
  refine ⟨?_, div_le_one_of_le₀ h1 hP.le⟩
  rw [div_le_div_iff₀ hC hP]
  linarith

/-- **Mean length tends to one** (`#rotating-mean`). `2 r / perim r → 1` as `r ↓ 0`, squeezed
between `1 / √(1 + b(r)⁻²)` and `1`, since `b(r) → +∞`. -/
theorem tendsto_meanLength :
    Tendsto (fun r => 2 * r / perim r) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun r => bb r ^ (-2 : ℤ)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [zpow_neg_two_eq]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_bb)
  have hlow : Tendsto (fun r => 1 / √(1 + bb r ^ (-2 : ℤ))) (𝓝[>] 0) (𝓝 1) := by
    have := ((h0.const_add 1).sqrt).inv₀ (by simp)
    simpa using this
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with r hr using (meanLength_bounds hr.1 hr.2).1
  · filter_upwards [hev] with r hr using (meanLength_bounds hr.1 hr.2).2

/-- `θ(exp (-exp t)) = t` for every real `t`: the radius with angle `t` is `exp (-exp t)`. -/
lemma theta_exp_neg_exp (t : ℝ) : theta (Real.exp (-Real.exp t)) = t := by
  rw [theta, one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_exp]

/-- **Opposite directions** (`#rotating-mean`). At `r = exp (-exp (2πj))` the angle is `2πj`
and `e(r) = (1, 0)`; at `r = exp (-exp ((2j + 1)π))` it is `(2j + 1)π` and `e(r) = (-1, 0)`. -/
theorem turning_radii (j : ℕ) :
    theta (Real.exp (-Real.exp (2 * π * j))) = 2 * π * j ∧
      Real.cos (theta (Real.exp (-Real.exp (2 * π * j)))) = 1 ∧
      Real.sin (theta (Real.exp (-Real.exp (2 * π * j)))) = 0 ∧
      theta (Real.exp (-Real.exp ((2 * j + 1) * π))) = (2 * j + 1) * π ∧
      Real.cos (theta (Real.exp (-Real.exp ((2 * j + 1) * π)))) = -1 ∧
      Real.sin (theta (Real.exp (-Real.exp ((2 * j + 1) * π)))) = 0 := by
  refine ⟨theta_exp_neg_exp _, ?_, ?_, theta_exp_neg_exp _, ?_, ?_⟩ <;>
    rw [theta_exp_neg_exp]
  · rw [show 2 * π * (j : ℝ) = j * (2 * π) by ring]
    exact Real.cos_nat_mul_two_pi j
  · rw [show 2 * π * (j : ℝ) = ((2 * j : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  · rw [show (2 * (j : ℝ) + 1) * π = j * (2 * π) + π by ring]
    exact Real.cos_nat_mul_two_pi_add_pi j
  · rw [show (2 * (j : ℝ) + 1) * π = ((2 * j + 1 : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _

lemma tendsto_exp_neg_exp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun j => Real.exp (-Real.exp (f j))) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => Real.exp_pos _⟩
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp hf))

/-- **The two radius sequences tend to zero** (`#rotating-mean`). Both
`exp (-exp (2πj))` and `exp (-exp ((2j + 1)π))` tend to `0` through positive values. -/
theorem tendsto_turning_radii :
    Tendsto (fun j : ℕ => Real.exp (-Real.exp (2 * π * j))) atTop (𝓝[>] 0) ∧
      Tendsto (fun j : ℕ => Real.exp (-Real.exp ((2 * j + 1) * π))) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨tendsto_exp_neg_exp (h.const_mul_atTop (by positivity)), tendsto_exp_neg_exp ?_⟩
  exact (tendsto_atTop_add_const_right _ 1 (h.const_mul_atTop two_pos)).atTop_mul_const
    Real.pi_pos

/-- **Angle change under rescaling** (`#half-turn`). For `y > 0`, `0 < r < 1` and `r y < 1`,
`θ(r y) - θ(r) = log (1 + log (1 / y) / log (1 / r))`. The hypotheses make `log (1 / r)` and
`log (1 / (r y)) = log (1 / r) + log (1 / y)` positive, so both outer logarithms are of positive
numbers. -/
theorem theta_mul_sub {r y : ℝ} (hy : 0 < y) (hr0 : 0 < r) (hr1 : r < 1) (hry : r * y < 1) :
    theta (r * y) - theta r = Real.log (1 + Real.log (1 / y) / Real.log (1 / r)) := by
  have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlry : Real.log (r * y) < 0 := Real.log_neg (by positivity) hry
  rw [Real.log_mul hr0.ne' hy.ne'] at hlry
  have hne : -Real.log r ≠ 0 := by linarith
  have hne' : -Real.log r + -Real.log y ≠ 0 := by linarith
  unfold theta
  rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv,
    Real.log_mul hr0.ne' hy.ne', neg_add,
    show 1 + -Real.log y / -Real.log r = (-Real.log r + -Real.log y) / -Real.log r by
      rw [eq_div_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne],
    Real.log_div hne' hne]

/-- **The rescaled angle converges** (`#half-turn`). For fixed `y > 0`,
`θ(r y) - θ(r) → 0` as `r ↓ 0`, because `log (1 / r) → +∞`. -/
theorem tendsto_theta_mul_sub {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => theta (r * y) - theta r) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min 1 y⁻¹) :=
    Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr hy))
  have h1 : Tendsto (fun r => Real.log (1 / y) / Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_bb
  have h1' := h1.const_add 1
  rw [add_zero] at h1'
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1'
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [hev] with r hr
  have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
  have hry : r * y < 1 := by
    have := hr.2.trans_le (min_le_right _ _)
    calc r * y < y⁻¹ * y := by gcongr
      _ = 1 := inv_mul_cancel₀ hy.ne'
  exact (theta_mul_sub hy hr.1 hr1 hry).symm

end RicciFlow.MeasureTheory.TurningNormalMean
