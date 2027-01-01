/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The algebra behind the halving time of a Bryant sphere

Source: *When does a Bryant sphere halve its radius?*, Chapter 1 of the Differential Geometry
Stacks Project, `two-conjectures/bryant-halving-time.html` (anchors `#certificate`, `#all-radii`,
`#integral-steps`, `#halving-change-of-variable`, `#tip-limit`, `#two-effects`), following
Brendle, Propositions 2.4–2.5.

**Setting.** Scale the three-dimensional Bryant soliton so that its tip scalar curvature is `1`.
On the time-zero profile `dρ² + a(ρ)² g_{S²}` use the coordinate `x = a²/8` and put
`w(x) = (da/dρ)²`; a prime on `w` means `d/dx`. Multiplying the tangential Ricci eigenvalue and
half the scalar curvature by `a²` gives the dimensionless functions
`B(x) = 1 - w - x w'` and `A(x) = 1 - w - 2 x w'`. Both are positive (positive sectional
curvature). The halving time of the sphere through `x`, rescaled by the initial scalar curvature
`R_p = A(x)/(4x)`, is `s½ = (A(x)/x) ∫_{x/4}^x dz / B(z)`. The page proves `s½ > 3/4` for every
finite radius.

**What this file proves.**
* `scalar_eq_two_tangential`, `profile_equation`: `A = 2B - 1 + w`, and Hamilton's identity
  `R + |∇f|² = 1` with `R = A/(4x)`, `|∇f|² = B²/(8xw)` and `B > 0` gives the first-order
  profile equation `x w' = 1 + w - √(w (8x + 2 + 2w))`.
* `inv_integral_mul_integral_ge`, `halving_time_ge`, `halving_time_gt`: for `B` continuous and
  positive on `[x/4, x]`, `(∫ 1/B)(∫ B) ≥ (3x/4)²`, so `s½ ≥ 3A/(4m)` with `m` the average of `B`,
  and `A > m` gives `s½ > 3/4`.
* `average_eq`, `three_mul_sub_average`, `difference_eq_sqrt`: if `B = 1 - (z w)'` then
  `m = 1 - 4w(x)/3 + w(x/4)/3`, and `3(A - m) = 6√(w(c + 2w)) - 6 - 5w - w(x/4)` with `c = 8x + 2`.
* `hasDerivAt_phi`, `phi_deriv_ge`, `strictMonoOn_phi`: `v ↦ 6√(v(c + 2v)) - 5v` has derivative
  at least `6√2 - 5 > 0` on `v > 0`, hence is strictly increasing there.
* `certQ_pos`, `lowerBound_pos`, `certificate`: the rational functions `L = P/Q - e`,
  `U = P/Q + e` of the page satisfy `Q > 0`, `L > 0` and the final inequality
  `36 L(x)(c + 2L(x)) > (6 + 5L(x) + U(x/4))²` for every `x > 0`, by the page's substitutions
  `x = 2 + u` and (in homogeneous form) `x = 2u/(1 + u)`. This covers the checks of `Q > 0`,
  `L > 0` and the final inequality in the page's Python certificate; its first-contact checks
  (`H > 0`, the signs of `S - H²`) and the comparison `L < w < U` they yield are **not proved
  here**, so the Python certificate is not replaced as a whole.
* `bounds_at_zero`, `hasDerivAt_lowerBound_zero`, `hasDerivAt_upperBound_zero`: both bounds
  equal `1` at the tip with slopes `-4/3 ∓ 1/54`.
* `halving_time_gt_of_bounds`: assembling the steps, if `B = 1 - (z w)'` is continuous and
  positive on `[x/4, x]`, `w` satisfies the profile equation at `x`, and `L(x) ≤ w(x)`,
  `w(x/4) ≤ U(x/4)`, then `(A(x)/x) ∫_{x/4}^x dz/B > 3/4`.
* `tip_time_bounds`, `cylinder_halving_time`: the elementary bounds behind the tip limit
  `3 log 2`, and the value `3/4` on the round cylinder (`A = B` constant).
-/

namespace RicciFlow.Geometry.Metric.RicciSoliton.BryantHalvingCertificate

noncomputable section

/-- The numerator `P(x) = 81 - 23x + 13x² + 5x³ - x⁴ + 3x⁵` of the page's rational
approximation `P/Q` to the Bryant profile `w(x) = (da/dρ)²`. -/
def certP (x : ℝ) : ℝ := 81 - 23 * x + 13 * x ^ 2 + 5 * x ^ 3 - x ^ 4 + 3 * x ^ 5

/-- The denominator `Q(x) = 81 + 85x + 69x² + 41x³ + 45x⁴ - 16x⁵ + 24x⁶` of the page's
rational approximation `P/Q`; it is positive for `x ≥ 0` (`certQ_pos`). -/
def certQ (x : ℝ) : ℝ :=
  81 + 85 * x + 69 * x ^ 2 + 41 * x ^ 3 + 45 * x ^ 4 - 16 * x ^ 5 + 24 * x ^ 6

/-- The error term `e(x) = x / (54 (1 + x)³)` of the certificate: the two bounds are
`P/Q ∓ e`. -/
def certE (x : ℝ) : ℝ := x / (54 * (1 + x) ^ 3)

/-- The page's lower bound `L = P/Q - e` for the Bryant profile `w`. -/
def lowerBound (x : ℝ) : ℝ := certP x / certQ x - certE x

/-- The page's upper bound `U = P/Q + e` for the Bryant profile `w`. -/
def upperBound (x : ℝ) : ℝ := certP x / certQ x + certE x

/-! ## Curvature algebra and the profile equation -/

/-- With `B = 1 - w - x w'` (the tangential Ricci eigenvalue times `a²`) and
`A = 1 - w - 2 x w'` (half the scalar curvature times `a²`), one has `A = 2B - 1 + w`.
A pure identity in the real numbers `x`, `w = w(x)`, `w' = w'(x)`. -/
theorem scalar_eq_two_tangential (x w w' : ℝ) :
    1 - w - 2 * x * w' = 2 * (1 - w - x * w') - 1 + w := by
  ring

/-- **The first-order profile equation.** Let `x > 0`, `w > 0` (the values `w(x)`, `w'(x)`).
Put `B = 1 - w - x w'` and `A = 1 - w - 2 x w'`, so `R = A/(4x)` is the scalar curvature and
`B²/(8 x w)` is `|∇f|²`. If `R + |∇f|² = 1` (Hamilton's identity) and `B > 0`, then
`x w' = 1 + w - √(w (8x + 2 + 2w))`.

Clearing denominators (this uses `x ≠ 0` and `w ≠ 0`) gives
`B² + 4wB + 2w² - 2w - 8xw = 0`, i.e. `(B + 2w)² = w (8x + 2 + 2w)`; since `B > 0` and `w > 0`,
`B + 2w` is the nonnegative square root. -/
theorem profile_equation {x w w' : ℝ} (hx : 0 < x) (hw : 0 < w) (hB : 0 < 1 - w - x * w')
    (h : (1 - w - 2 * x * w') / (4 * x) + (1 - w - x * w') ^ 2 / (8 * x * w) = 1) :
    x * w' = 1 + w - Real.sqrt (w * (8 * x + 2 + 2 * w)) := by
  have h4 : (0 : ℝ) < 4 * x := by positivity
  have h8 : (0 : ℝ) < 8 * x * w := by positivity
  rw [div_add_div _ _ h4.ne' h8.ne', div_eq_one_iff_eq (by positivity)] at h
  have h2 : 4 * x * ((1 - w - x * w' + 2 * w) ^ 2) =
      4 * x * (w * (8 * x + 2 + 2 * w)) := by
    linear_combination h
  have hq := mul_left_cancel₀ h4.ne' h2
  have hs : Real.sqrt (w * (8 * x + 2 + 2 * w)) = 1 - w - x * w' + 2 * w := by
    rw [← hq]
    exact Real.sqrt_sq (by linarith)
  rw [hs]
  ring

/-! ## The reduction by the Cauchy–Schwarz inequality -/

/-- **Cauchy–Schwarz for the halving integral.** If `B` is continuous and positive on
`[x/4, x]` with `x > 0`, then `(∫_{x/4}^x 1/B) (∫_{x/4}^x B) ≥ (3x/4)²`; the interval has
length `3x/4`.

Proof: with `I = ∫ B > 0` and `t = (3x/4)/I`, the pointwise inequality
`2t - t² B ≤ 1/B` (equivalent to `(1 - tB)² ≥ 0`, using `B > 0`) integrates to
`(3x/4)²/I ≤ ∫ 1/B`. -/
theorem inv_integral_mul_integral_ge {x : ℝ} {B : ℝ → ℝ} (hx : 0 < x)
    (hB : ContinuousOn B (Set.Icc (x / 4) x)) (hBpos : ∀ z ∈ Set.Icc (x / 4) x, 0 < B z) :
    (3 * x / 4) ^ 2 ≤ (∫ z in x / 4..x, 1 / B z) * (∫ z in x / 4..x, B z) := by
  have hle : x / 4 ≤ x := by linarith
  have hBi : IntervalIntegrable B MeasureTheory.volume (x / 4) x := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hle]
  have hJi : IntervalIntegrable (fun z => 1 / B z) MeasureTheory.volume (x / 4) x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact continuousOn_const.div hB (fun z hz => (hBpos z hz).ne')
  have hI : 0 < ∫ z in x / 4..x, B z :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hBi
      (fun z hz => hBpos z (Set.Ioo_subset_Icc_self hz)) (by linarith)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 * x / 4 / ∫ z in x / 4..x, B z := ⟨_, rfl⟩
  have key : (∫ z in x / 4..x, (2 * t - B z * t ^ 2)) ≤ ∫ z in x / 4..x, 1 / B z := by
    apply intervalIntegral.integral_mono_on hle
    · exact intervalIntegrable_const.sub (hBi.mul_const _)
    · exact hJi
    · intro z hz
      have hb := hBpos z hz
      rw [le_div_iff₀ hb]
      nlinarith [sq_nonneg (1 - t * B z)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hBi.mul_const _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, smul_eq_mul] at key
  generalize (∫ z in x / 4..x, B z) = I at hI ht key
  generalize (∫ z in x / 4..x, 1 / B z) = J at key
  have e : (x - x / 4) * (2 * t) - I * t ^ 2 = (3 * x / 4) ^ 2 / I := by
    rw [ht]
    field_simp
    ring
  rw [e, div_le_iff₀ hI] at key
  exact key

/-- **Lower bound for the rescaled halving time.** With `m = (∫_{x/4}^x B)/(3x/4)` the average
of `B` and `A₀ > 0` (the value `A(x)`), `(A₀/x) ∫_{x/4}^x 1/B ≥ 3 A₀/(4m)`. Uses
`inv_integral_mul_integral_ge` and the positivity of `∫ B`. -/
theorem halving_time_ge {x A₀ : ℝ} {B : ℝ → ℝ} (hx : 0 < x) (hA : 0 < A₀)
    (hB : ContinuousOn B (Set.Icc (x / 4) x)) (hBpos : ∀ z ∈ Set.Icc (x / 4) x, 0 < B z) :
    3 * A₀ / (4 * ((∫ z in x / 4..x, B z) / (3 * x / 4))) ≤
      A₀ / x * (∫ z in x / 4..x, 1 / B z) := by
  have hCS := inv_integral_mul_integral_ge hx hB hBpos
  have hBi : IntervalIntegrable B MeasureTheory.volume (x / 4) x := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by linarith : x / 4 ≤ x)]
  have hI : 0 < ∫ z in x / 4..x, B z :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hBi
      (fun z hz => hBpos z (Set.Ioo_subset_Icc_self hz)) (by linarith)
  generalize (∫ z in x / 4..x, B z) = I at hI hCS ⊢
  generalize (∫ z in x / 4..x, 1 / B z) = J at hCS ⊢
  have e : A₀ / x * J - 3 * A₀ / (4 * (I / (3 * x / 4))) =
      A₀ / (x * I) * (J * I - (3 * x / 4) ^ 2) := by
    field_simp
  have : 0 ≤ A₀ / (x * I) * (J * I - (3 * x / 4) ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **The strict bound `s½ > 3/4`.** If `B` is continuous and positive on `[x/4, x]` and
`A₀` exceeds the average `m = (∫_{x/4}^x B)/(3x/4)`, then `(A₀/x) ∫_{x/4}^x 1/B > 3/4`.
(Positivity of `B` gives `m > 0`, hence `A₀ > 0`; then `3A₀/(4m) > 3/4`.) -/
theorem halving_time_gt {x A₀ : ℝ} {B : ℝ → ℝ} (hx : 0 < x)
    (hB : ContinuousOn B (Set.Icc (x / 4) x)) (hBpos : ∀ z ∈ Set.Icc (x / 4) x, 0 < B z)
    (hm : (∫ z in x / 4..x, B z) / (3 * x / 4) < A₀) :
    3 / 4 < A₀ / x * (∫ z in x / 4..x, 1 / B z) := by
  have hBi : IntervalIntegrable B MeasureTheory.volume (x / 4) x := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by linarith : x / 4 ≤ x)]
  have hI : 0 < ∫ z in x / 4..x, B z :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hBi
      (fun z hz => hBpos z (Set.Ioo_subset_Icc_self hz)) (by linarith)
  have hm0 : 0 < (∫ z in x / 4..x, B z) / (3 * x / 4) := by
      positivity
  have hA : 0 < A₀ := lt_trans hm0 hm
  have hge := halving_time_ge hx hA hB hBpos
  generalize (∫ z in x / 4..x, B z) / (3 * x / 4) = m at hm0 hm hge
  have : 3 / 4 < 3 * A₀ / (4 * m) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ## The average of `B` and the rewriting of `3(A - m)` -/

/-- **The average of `B`.** If `z ↦ z w(z)` has derivative `g` on `[x/4, x]` (`x > 0`) and `g`
is interval integrable, then the average of `B = 1 - g` over `[x/4, x]` is
`1 - 4w(x)/3 + w(x/4)/3`. Fundamental theorem of calculus; the division by the length `3x/4`
uses `x ≠ 0`. -/
theorem average_eq {x : ℝ} {w g : ℝ → ℝ} (hx : 0 < x)
    (hF : ∀ z ∈ Set.Icc (x / 4) x, HasDerivAt (fun z => z * w z) (g z) z)
    (hg : IntervalIntegrable g MeasureTheory.volume (x / 4) x) :
    (∫ z in x / 4..x, (1 - g z)) / (3 * x / 4) = 1 - 4 * w x / 3 + w (x / 4) / 3 := by
  have hle : x / 4 ≤ x := by linarith
  have hFT : (∫ z in x / 4..x, g z) = x * w x - x / 4 * w (x / 4) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => z * w z)
      (fun z hz => hF z (by rwa [Set.uIcc_of_le hle] at hz)) hg
  rw [intervalIntegral.integral_sub intervalIntegrable_const hg, hFT,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- `3(A - m) = -6 x w' + w - w₄` where `A = 1 - w - 2 x w'`, `m = 1 - 4w/3 + w₄/3`
(`w = w(x)`, `w₄ = w(x/4)`). A ring identity. -/
theorem three_mul_sub_average (x w w' w₄ : ℝ) :
    3 * ((1 - w - 2 * x * w') - (1 - 4 * w / 3 + w₄ / 3)) = -6 * x * w' + w - w₄ := by
  ring

/-- Substituting the profile equation `x w' = 1 + w - √(w(c + 2w))`, `c = 8x + 2`:
`-6 x w' + w - w₄ = 6√(w(c + 2w)) - 6 - 5w - w₄`. -/
theorem difference_eq_sqrt {x w w' w₄ : ℝ}
    (h : x * w' = 1 + w - Real.sqrt (w * (8 * x + 2 + 2 * w))) :
    -6 * x * w' + w - w₄ = 6 * Real.sqrt (w * (8 * x + 2 + 2 * w)) - 6 - 5 * w - w₄ := by
  linear_combination -6 * h

/-! ## Monotonicity of `6√(v(c + 2v)) - 5v` -/

/-- For `c > 0` and `v > 0`, `φ(v) = 6√(v(c + 2v)) - 5v` has derivative
`3(c + 4v)/√(v(c + 2v)) - 5` at `v`. (`v(c + 2v) > 0` makes the square root differentiable.) -/
theorem hasDerivAt_phi {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    HasDerivAt (fun v => 6 * Real.sqrt (v * (c + 2 * v)) - 5 * v)
      (3 * (c + 4 * v) / Real.sqrt (v * (c + 2 * v)) - 5) v := by
  have hS : 0 < v * (c + 2 * v) := by
      positivity
  have h1 : HasDerivAt (fun v => v * (c + 2 * v)) (1 * (c + 2 * v) + v * (0 + 2 * 1)) v :=
    (hasDerivAt_id' v).mul ((hasDerivAt_const v c).add ((hasDerivAt_id' v).const_mul 2))
  have h3 := ((h1.sqrt hS.ne').const_mul 6).sub ((hasDerivAt_id' v).const_mul 5)
  have hs := Real.sqrt_pos.mpr hS
  convert h3 using 1
  field_simp
  ring

/-- For `c > 0`, `v > 0`: `3(c + 4v)/√(v(c + 2v)) - 5 ≥ 6√2 - 5`, because
`(c + 4v)² = 8 v(c + 2v) + c² ≥ 8 v(c + 2v)`. -/
theorem phi_deriv_ge {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    6 * Real.sqrt 2 - 5 ≤ 3 * (c + 4 * v) / Real.sqrt (v * (c + 2 * v)) - 5 := by
  have hS : 0 < v * (c + 2 * v) := by
      positivity
  have hs := Real.sqrt_pos.mpr hS
  have key : Real.sqrt (8 * (v * (c + 2 * v))) ≤ c + 4 * v := by
    rw [show c + 4 * v = Real.sqrt ((c + 4 * v) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h8 : Real.sqrt (8 * (v * (c + 2 * v))) =
      2 * Real.sqrt 2 * Real.sqrt (v * (c + 2 * v)) := by
    rw [show (8 : ℝ) * (v * (c + 2 * v)) = 2 ^ 2 * 2 * (v * (c + 2 * v)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h8] at key
  have : 6 * Real.sqrt 2 ≤ 3 * (c + 4 * v) / Real.sqrt (v * (c + 2 * v)) := by
    rw [le_div_iff₀ hs]
    linarith
  linarith

/-- `6√2 - 5 > 0`, since `(5/6)² < 2`. -/
theorem six_sqrt_two_sub_five_pos : 0 < 6 * Real.sqrt 2 - 5 := by
  have : (5 / 6 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- For `c > 0`, `φ(v) = 6√(v(c + 2v)) - 5v` is strictly increasing on `v > 0`: its derivative
is at least `6√2 - 5 > 0` there. -/
theorem strictMonoOn_phi {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun v => 6 * Real.sqrt (v * (c + 2 * v)) - 5 * v) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun v hv => (hasDerivAt_phi hc hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    rw [(hasDerivAt_phi hc hv).deriv]
    linarith [phi_deriv_ge hc hv, six_sqrt_two_sub_five_pos]

/-- **From the bounds to `A > m`.** Let `c > 0`, `0 < l ≤ w` and `w₄ ≤ u`. If the squared
comparison `(6 + 5l + u)² < 36 l (c + 2l)` holds, then `6√(w(c + 2w)) - 6 - 5w - w₄ > 0`.

Monotonicity of `φ` (`strictMonoOn_phi`, using `l > 0`) replaces `w` by `l`; `w₄ ≤ u` replaces
`w₄` by `u`; and `6√(l(c + 2l)) = √(36 l(c + 2l)) > 6 + 5l + u` (trivially when the right side is
negative). -/
theorem difference_pos_of_bounds {c w w₄ l u : ℝ} (hc : 0 < c) (hl : 0 < l) (hlw : l ≤ w)
    (hu : w₄ ≤ u) (hcert : (6 + 5 * l + u) ^ 2 < 36 * l * (c + 2 * l)) :
    0 < 6 * Real.sqrt (w * (c + 2 * w)) - 6 - 5 * w - w₄ := by
  have hmono : 6 * Real.sqrt (l * (c + 2 * l)) - 5 * l ≤
      6 * Real.sqrt (w * (c + 2 * w)) - 5 * w :=
    (strictMonoOn_phi hc).monotoneOn (Set.mem_Ioi.mpr hl) (Set.mem_Ioi.mpr (hl.trans_le hlw)) hlw
  have hsq : 6 + 5 * l + u < 6 * Real.sqrt (l * (c + 2 * l)) := by
    rcases lt_or_ge (6 + 5 * l + u) 0 with hneg | hnn
    · have := Real.sqrt_nonneg (l * (c + 2 * l))
      linarith
    · have h36 : 6 * Real.sqrt (l * (c + 2 * l)) = Real.sqrt (36 * l * (c + 2 * l)) := by
        rw [show 36 * l * (c + 2 * l) = 6 ^ 2 * (l * (c + 2 * l)) by ring,
          Real.sqrt_mul (show (0 : ℝ) ≤ 6 ^ 2 by norm_num) (l * (c + 2 * l)),
          Real.sqrt_sq (by norm_num)]
      rw [h36]
      exact (Real.lt_sqrt hnn).mpr hcert
  linarith

/-! ## The certificate -/

/-- `Q(x) > 0` for `x ≥ 0`: `Q = 81 + 85x + 69x² + 41x³ + x⁴(24x² - 16x + 45)` and
`24x² - 16x + 45 > 0`. -/
theorem certQ_pos {x : ℝ} (hx : 0 ≤ x) : 0 < certQ x := by
  have h1 : 0 ≤ x ^ 4 * (24 * x ^ 2 - 16 * x + 45) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg (x - 1 / 3)])
  have e : certQ x =
      81 + 85 * x + 69 * x ^ 2 + 41 * x ^ 3 + x ^ 4 * (24 * x ^ 2 - 16 * x + 45) := by
    unfold certQ
    ring
  rw [e]
  have : 0 ≤ 85 * x + 69 * x ^ 2 + 41 * x ^ 3 := by positivity
  linarith

/-- `L(x)` as one fraction: `L = (54 P (1 + x)³ - x Q)/(54 Q (1 + x)³)` for `x ≥ 0`. -/
private lemma lowerBound_eq {x : ℝ} (hx : 0 ≤ x) :
    lowerBound x = (54 * certP x * (1 + x) ^ 3 - x * certQ x) / (54 * certQ x * (1 + x) ^ 3) := by
  have hQ := certQ_pos hx
  unfold lowerBound certE
  rw [div_sub_div _ _ hQ.ne' (by positivity)]
  congr 1 <;> ring

/-- `U(x/4)` as one fraction, for `x ≥ 0`. -/
private lemma upperBound_quarter_eq {x : ℝ} (hx : 0 ≤ x) :
    upperBound (x / 4) = (54 * certP (x / 4) * (1 + x / 4) ^ 3 + x / 4 * certQ (x / 4)) /
      (54 * certQ (x / 4) * (1 + x / 4) ^ 3) := by
  have hQ := certQ_pos (by positivity : (0 : ℝ) ≤ x / 4)
  unfold upperBound certE
  rw [div_add_div _ _ hQ.ne' (by positivity)]
  congr 1 <;> ring

/-- `L(x) > 0` for `x > 0`: the numerator `54 P (1 + x)³ - x Q` expands to a polynomial with
positive coefficients and the denominator is positive by `certQ_pos`. -/
theorem lowerBound_pos {x : ℝ} (hx : 0 < x) : 0 < lowerBound x := by
  have hQ := certQ_pos hx.le
  rw [lowerBound_eq hx.le]
  apply div_pos _ (by positivity)
  have e : 54 * certP x * (1 + x) ^ 3 - x * certQ x =
    4374 + 11799 * x + 10013 * x ^ 2 + 2955 * x ^ 3 + 1579 * x ^ 4 + 1467 * x ^ 5 + 610 * x ^ 6
      + 408 * x ^ 7 + 162 * x ^ 8 := by
    unfold certP certQ
    ring
  rw [e]
  positivity

/-- Clearing the denominators `d, e > 0` in the final comparison. -/
private lemma clear_denominators {a d b e c : ℝ} (hd : 0 < d) (he : 0 < e)
    (h : 0 < 36 * a * e ^ 2 * (c * d + 2 * a) - (6 * d * e + 5 * a * e + b * d) ^ 2) :
    (6 + 5 * (a / d) + b / e) ^ 2 < 36 * (a / d) * (c + 2 * (a / d)) := by
  have e1 : (6 + 5 * (a / d) + b / e) ^ 2 = (6 * d * e + 5 * a * e + b * d) ^ 2 / (d * e) ^ 2 := by
    field_simp
  have e2 : 36 * (a / d) * (c + 2 * (a / d)) = 36 * a * e ^ 2 * (c * d + 2 * a) / (d * e) ^ 2 := by
    field_simp
  rw [e1, e2]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

set_option maxHeartbeats 4000000 in
-- The two `ring` identities below expand degree-35 polynomials with 30-digit coefficients.
/-- The cleared certificate polynomial is positive for `x > 0`. For `x ≥ 2` write `x = 2 + u`:
`4¹⁸ F` becomes `186624` times a polynomial in `u ≥ 0` with positive coefficients. For
`0 < x < 2` put `y = 2 - x > 0`: `4¹⁸ 2³⁵ F` becomes `186624 ∑ g_k x^k y^(35-k)` with `g_k ≥ 0`
(the homogeneous form of the page's substitution `x = 2u/(1 + u)`). -/
private lemma certificate_poly_pos {x : ℝ} (hx : 0 < x) :
    0 < 36 * (54 * certP x * (1 + x) ^ 3 - x * certQ x) *
        (54 * certQ (x / 4) * (1 + x / 4) ^ 3) ^ 2 *
        ((8 * x + 2) * (54 * certQ x * (1 + x) ^ 3) +
          2 * (54 * certP x * (1 + x) ^ 3 - x * certQ x)) -
      (6 * (54 * certQ x * (1 + x) ^ 3) * (54 * certQ (x / 4) * (1 + x / 4) ^ 3) +
        5 * (54 * certP x * (1 + x) ^ 3 - x * certQ x) *
          (54 * certQ (x / 4) * (1 + x / 4) ^ 3) +
        (54 * certP (x / 4) * (1 + x / 4) ^ 3 + x / 4 * certQ (x / 4)) *
          (54 * certQ x * (1 + x) ^ 3)) ^ 2 := by
  rcases le_or_gt 2 x with h2 | h2
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = 2 + u := ⟨x - 2, by linarith, by ring⟩
    have hpos : 0 < 186624 * (
    14400512425526431866916110336 + 81480033053528269077357133824 * u
      + 219673878535329900032073793536 * u ^ 2 + 372167829836558956539723350016 * u ^ 3
      + 438645026809159898394971160576 * u ^ 4 + 374172468625594893667605995520 * u ^ 5
      + 230385140229849457858267455488 * u ^ 6 + 96244776476207108323426940928 * u ^ 7
      + 21636798474691128220929866240 * u ^ 8 + 623263917754101237078127104 * u ^ 9
      + 3567898959009017357790453248 * u ^ 10 + 8498260644790399785901667456 * u ^ 11
      + 8783372559134473978168804160 * u ^ 12 + 6138273737890003697251413920 * u ^ 13
      + 3306222753994465315866453088 * u ^ 14 + 1454695085894637528054705896 * u ^ 15
      + 539965226852906697120167263 * u ^ 16 + 172650722802480376111280064 * u ^ 17
      + 48276267952357633533861800 * u ^ 18 + 11943309307691457689545818 * u ^ 19
      + 2637950613693514976273654 * u ^ 20 + 523582814512798040299888 * u ^ 21
      + 93746029870293537023813 * u ^ 22 + 15160129737316336420320 * u ^ 23
      + 2211986994273068554511 * u ^ 24 + 290386188787073813598 * u ^ 25
      + 34152900418681983968 * u ^ 26 + 3576590652607917718 * u ^ 27
      + 330406659585333611 * u ^ 28 + 26536692004188882 * u ^ 29 + 1812585029460111 * u ^ 30
      + 101994778059228 * u ^ 31 + 4518537033420 * u ^ 32 + 147234788640 * u ^ 33
      + 3133717308 * u ^ 34 + 32752512 * u ^ 35) := by
      positivity
    refine lt_of_mul_lt_mul_right (a := (4 : ℝ) ^ 18) ?_ (by positivity)
    rw [zero_mul]
    convert hpos using 1
    unfold certP certQ
    ring
  · obtain ⟨y, hy, hxy⟩ : ∃ y : ℝ, 0 < y ∧ y = 2 - x := ⟨2 - x, by linarith, rfl⟩
    have hpos : 0 < 186624 * (
    44777118661788869591040 * x * y ^ 34 + 2301956456884405989801984 * x ^ 2 * y ^ 33
      + 57112544541250633705979904 * x ^ 3 * y ^ 32
      + 911150784917018267401322496 * x ^ 4 * y ^ 31
      + 10507735359074420188948463616 * x ^ 5 * y ^ 30
      + 93365549151450871767228219392 * x ^ 6 * y ^ 29
      + 665276566268019221171821084672 * x ^ 7 * y ^ 28
      + 3906745635218658883138775678976 * x ^ 8 * y ^ 27
      + 19282893151766873352355828465664 * x ^ 9 * y ^ 26
      + 81182918658968101997154793422848 * x ^ 10 * y ^ 25
      + 294843885812360493466394511278080 * x ^ 11 * y ^ 24
      + 931901066208388393878529915224064 * x ^ 12 * y ^ 23
      + 2581020228840658485326765847216128 * x ^ 13 * y ^ 22
      + 6298038205587395191186764764282880 * x ^ 14 * y ^ 21
      + 13596763808315700157912213921726464 * x ^ 15 * y ^ 20
      + 26053490778472669746344810918641664 * x ^ 16 * y ^ 19
      + 44411647856463812945930369061158912 * x ^ 17 * y ^ 18
      + 67450032564716675955046415988228096 * x ^ 18 * y ^ 17
      + 91337225285062164261159103217729536 * x ^ 19 * y ^ 16
      + 110279760845989169232403130545340416 * x ^ 20 * y ^ 15
      + 118629458356749112138112361956638720 * x ^ 21 * y ^ 14
      + 113511988206684754968194568065646592 * x ^ 22 * y ^ 13
      + 96369628633079129914384937508405248 * x ^ 23 * y ^ 12
      + 72329117433059514008579128694013952 * x ^ 24 * y ^ 11
      + 47755505019536720896906276814323712 * x ^ 25 * y ^ 10
      + 27557763171379041301427417104908288 * x ^ 26 * y ^ 9
      + 13780861759729709146290700669812736 * x ^ 27 * y ^ 8
      + 5905871378643328282621131137744896 * x ^ 28 * y ^ 7
      + 2137378623234786621519609187794944 * x ^ 29 * y ^ 6
      + 640426314607540688114580375207936 * x ^ 30 * y ^ 5
      + 154552382473341862601807572500480 * x ^ 31 * y ^ 4
      + 28850366066982853816087191945216 * x ^ 32 * y ^ 3
      + 3906358159689624263683095724032 * x ^ 33 * y ^ 2
      + 341057868786368577187349594112 * x ^ 34 * y + 14400512425526431866916110336 * x ^ 35) := by
      positivity
    refine lt_of_mul_lt_mul_right (a := (4 : ℝ) ^ 18 * 2 ^ 35) ?_ (by positivity)
    rw [zero_mul]
    convert hpos using 1
    rw [hxy]
    unfold certP certQ
    ring

/-- **The page's final certificate inequality.** For every `x > 0`,
`(6 + 5 L(x) + U(x/4))² < 36 L(x) (8x + 2 + 2 L(x))`. Both bounds are written as single
fractions with positive denominators, the denominators are cleared, and the resulting
polynomial (degree 35) is shown positive by `certificate_poly_pos`. This is the full claim the
page's Python script `bryant-halving-certificate.py` checks for this final inequality. -/
theorem certificate {x : ℝ} (hx : 0 < x) :
    (6 + 5 * lowerBound x + upperBound (x / 4)) ^ 2 <
      36 * lowerBound x * (8 * x + 2 + 2 * lowerBound x) := by
  have hQ := certQ_pos hx.le
  have hQ4 := certQ_pos (by positivity : (0 : ℝ) ≤ x / 4)
  rw [lowerBound_eq hx.le, upperBound_quarter_eq hx.le]
  exact clear_denominators (by positivity) (by positivity) (certificate_poly_pos hx)

/-- At the tip both bounds equal `1`: `P(0) = Q(0) = 81` and `e(0) = 0`. -/
theorem bounds_at_zero : lowerBound 0 = 1 ∧ upperBound 0 = 1 := by
  norm_num [lowerBound, upperBound, certP, certQ, certE]

private lemma hasDerivAt_certP_zero : HasDerivAt certP (-23) 0 :=
  ((((((hasDerivAt_const (0 : ℝ) (81 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).const_mul 23)).add
    ((hasDerivAt_pow 2 0).const_mul 13)).add ((hasDerivAt_pow 3 0).const_mul 5)).sub
    (hasDerivAt_pow 4 0)).add ((hasDerivAt_pow 5 0).const_mul 3)).congr_deriv (by norm_num)

private lemma hasDerivAt_certQ_zero : HasDerivAt certQ 85 0 :=
  ((((((((hasDerivAt_const (0 : ℝ) (81 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).const_mul 85)).add
    ((hasDerivAt_pow 2 0).const_mul 69)).add ((hasDerivAt_pow 3 0).const_mul 41)).add
    ((hasDerivAt_pow 4 0).const_mul 45)).sub ((hasDerivAt_pow 5 0).const_mul 16)).add
    ((hasDerivAt_pow 6 0).const_mul 24))).congr_deriv (by norm_num)

private lemma hasDerivAt_certE_zero : HasDerivAt certE (1 / 54) 0 :=
  ((hasDerivAt_id' (0 : ℝ)).div
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' (0 : ℝ))).pow 3).const_mul 54)
    (by norm_num)).congr_deriv (by norm_num)

/-- The slope of `L` at the tip is `-4/3 - 1/54`: `(P/Q)'(0) = (-23·81 - 81·85)/81² = -4/3` and
`e'(0) = 1/54`. -/
theorem hasDerivAt_lowerBound_zero : HasDerivAt lowerBound (-4 / 3 - 1 / 54) 0 :=
  ((hasDerivAt_certP_zero.div hasDerivAt_certQ_zero (by norm_num [certQ])).sub
    hasDerivAt_certE_zero).congr_deriv (by norm_num [certP, certQ])

/-- The slope of `U` at the tip is `-4/3 + 1/54`. -/
theorem hasDerivAt_upperBound_zero : HasDerivAt upperBound (-4 / 3 + 1 / 54) 0 :=
  ((hasDerivAt_certP_zero.div hasDerivAt_certQ_zero (by norm_num [certQ])).add
    hasDerivAt_certE_zero).congr_deriv (by norm_num [certP, certQ])

/-! ## Assembly -/

/-- **`s½ > 3/4` from the two bounds.** Let `x > 0`, let `B` be continuous and positive on
`[x/4, x]` with `B = 1 - g` there, where `g` is the derivative of `z ↦ z w(z)`. Suppose `w`
satisfies the profile equation at `x`, `x w' = 1 + w(x) - √(w(x)(8x + 2 + 2w(x)))`, and the
bounds `L(x) ≤ w(x)` and `w(x/4) ≤ U(x/4)` hold. Then, with `A(x) = 1 - w(x) - 2 x w'`,
`(A(x)/x) ∫_{x/4}^x dz/B(z) > 3/4`.

The bounds `L ≤ w ≤ U` for the Bryant profile are hypotheses here (the page derives them by a
first-contact comparison, **not proved here**); every other step is proved above:
`average_eq`, `three_mul_sub_average`, `difference_eq_sqrt`, `lowerBound_pos`, `certificate`,
`difference_pos_of_bounds` and `halving_time_gt`. -/
theorem halving_time_gt_of_bounds {x w' : ℝ} {w g B : ℝ → ℝ} (hx : 0 < x)
    (hB : ContinuousOn B (Set.Icc (x / 4) x)) (hBpos : ∀ z ∈ Set.Icc (x / 4) x, 0 < B z)
    (hF : ∀ z ∈ Set.Icc (x / 4) x, HasDerivAt (fun z => z * w z) (g z) z)
    (hBg : ∀ z ∈ Set.Icc (x / 4) x, B z = 1 - g z)
    (hprof : x * w' = 1 + w x - Real.sqrt (w x * (8 * x + 2 + 2 * w x)))
    (hL : lowerBound x ≤ w x) (hU : w (x / 4) ≤ upperBound (x / 4)) :
    3 / 4 < (1 - w x - 2 * x * w') / x * (∫ z in x / 4..x, 1 / B z) := by
  have hle : x / 4 ≤ x := by linarith
  have hc1 : ContinuousOn (fun z => 1 - B z) (Set.Icc (x / 4) x) := continuousOn_const.sub hB
  have hgc : ContinuousOn g (Set.Icc (x / 4) x) :=
    hc1.congr (fun z hz => by change g z = 1 - B z; rw [hBg z hz]; ring)
  have hgi : IntervalIntegrable g MeasureTheory.volume (x / 4) x := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hle]
  have hint : (∫ z in x / 4..x, B z) = ∫ z in x / 4..x, (1 - g z) :=
    intervalIntegral.integral_congr (fun z hz => hBg z (by rwa [Set.uIcc_of_le hle] at hz))
  have hm : (∫ z in x / 4..x, B z) / (3 * x / 4) = 1 - 4 * w x / 3 + w (x / 4) / 3 := by
    rw [hint]
    exact average_eq hx hF hgi
  apply halving_time_gt hx hB hBpos
  rw [hm]
  have hd := difference_pos_of_bounds (by linarith : (0 : ℝ) < 8 * x + 2) (lowerBound_pos hx)
    hL hU (certificate hx)
  have h3 := three_mul_sub_average x (w x) w' (w (x / 4))
  have h4 := difference_eq_sqrt (w₄ := w (x / 4)) hprof
  linarith

/-! ## The tip limit and the cylinder -/

/-- **Bounds behind the tip limit.** If the tangential Ricci eigenvalue lies within `ε` of `1/3`
(`0 < ε < 1/3`), the ordinary halving time lies between `log 2/(1/3 + ε)` and
`log 2/(1/3 - ε)`; these numbers bracket `3 log 2` strictly. (The limit statement itself and
the ODE `d log a/dτ = -λ` are not proved here.) -/
theorem tip_time_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 3) :
    Real.log 2 / (1 / 3 + ε) < 3 * Real.log 2 ∧ 3 * Real.log 2 < Real.log 2 / (1 / 3 - ε) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  constructor
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hε hl]
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos hε hl]

/-- **The round cylinder.** If `A = B = b > 0` are constant (on the shrinking cylinder
`b = 1`), the rescaled halving time `(A/x) ∫_{x/4}^x dz/B` equals `3/4` for every `x > 0`. -/
theorem cylinder_halving_time {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    b / x * (∫ _z in x / 4..x, 1 / b) = 3 / 4 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

end

end RicciFlow.Geometry.Metric.RicciSoliton.BryantHalvingCertificate
