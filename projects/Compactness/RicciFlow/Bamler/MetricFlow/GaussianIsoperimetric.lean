/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianQuantile
import RicciFlow.Bamler.MetricFlow.GaussianQuantileCalculus
import RicciFlow.Bamler.MetricFlow.GaussianEvent
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Gaussian isoperimetric profile and the inverse profile

Write `Φ` for Bamler's profile `gaussianProfile` (the CDF of `N(0, 2)`), `φ = Φ'` for its density
and `K` for the inverse profile on `(0, 1)`.

* `K` is differentiable on `(0, 1)` with `K' = 1 / φ(K)` (`hasDerivAt_gaussianQuantileReal`);
* the Gaussian isoperimetric profile `I = φ ∘ K` has `I' = -K/2`, so it is concave
  (`concaveOn_gaussianIsoperimetric`);
* `K' = 1/I` has derivative `2π K exp(K²/2)`, which is nondecreasing, so `K'` is convex.

Consequently, for `v ≤ u` in `(0, 1)`, the gap `K(m + λh) - K(m - λh)` is convex in `λ`
(`quantile_central_gap_le`), and `x ↦ K(v + (u - v) Φ(x))` is 1-Lipschitz
(`quantile_mixture_gap_le`). The file ends with the numerical bound `K(p) - K(1 - p) ≤ 2` for
`1/2 ≤ p ≤ 7/10` (`quantile_gap_le_two`).
-/

open Set Filter Topology

noncomputable section

namespace Bamler

/-! ### The isoperimetric profile and the slope of the inverse profile -/

/-- The Gaussian isoperimetric profile `I = φ ∘ K`, relevant on `(0, 1)`. -/
def gaussianIsoperimetric (y : ℝ) : ℝ := gaussianDensity (gaussianQuantileReal y)

/-- The isoperimetric profile is positive. -/
theorem gaussianIsoperimetric_pos (y : ℝ) : 0 < gaussianIsoperimetric y :=
  gaussianDensity_pos _

/-- The isoperimetric profile at `Φ(x)` is the density at `x`. -/
@[simp] theorem gaussianIsoperimetric_gaussianProfile (x : ℝ) :
    gaussianIsoperimetric (gaussianProfile x) = gaussianDensity x := by
  simp [gaussianIsoperimetric]

/-- The slope `K' = 1 / I` of the inverse profile. -/
def gaussianQuantileSlope (y : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi) * Real.exp (gaussianQuantileReal y ^ 2 / 4)

/-- The slope of the inverse profile is the reciprocal of the isoperimetric profile. -/
theorem gaussianQuantileSlope_eq_inv (y : ℝ) :
    gaussianQuantileSlope y = (gaussianIsoperimetric y)⁻¹ := by
  unfold gaussianQuantileSlope gaussianIsoperimetric gaussianDensity
  rw [mul_inv, inv_inv, neg_div, Real.exp_neg, inv_inv]

/-- The inverse profile has derivative `K'(y) = 1 / I(y)` on `(0, 1)`. -/
theorem hasDerivAt_gaussianQuantileReal_slope {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianQuantileReal (gaussianQuantileSlope y) y := by
  rw [gaussianQuantileSlope_eq_inv]
  exact hasDerivAt_gaussianQuantileReal hy

/-- The isoperimetric profile has derivative `-K/2` on `(0, 1)`. -/
theorem hasDerivAt_gaussianIsoperimetric {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianIsoperimetric (-(gaussianQuantileReal y) / 2) y := by
  have h := (hasDerivAt_gaussianDensity (gaussianQuantileReal y)).comp y
    (hasDerivAt_gaussianQuantileReal hy)
  have hne := (gaussianDensity_pos (gaussianQuantileReal y)).ne'
  have he : -(gaussianQuantileReal y) / 2 = gaussianDensity (gaussianQuantileReal y) *
      (-(gaussianQuantileReal y) / 2) * (gaussianDensity (gaussianQuantileReal y))⁻¹ := by
    field_simp
  rw [he]
  exact h

/-- The Gaussian isoperimetric profile is concave on `(0, 1)`. -/
theorem concaveOn_gaussianIsoperimetric : ConcaveOn ℝ (Ioo 0 1) gaussianIsoperimetric := by
  have hd (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) := hasDerivAt_gaussianIsoperimetric hy
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 1)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro a ha b hb hab
    rw [(hd a ha).deriv, (hd b hb).deriv]
    have := monotoneOn_gaussianQuantileReal ha hb hab
    linarith

/-- The function `z ↦ z exp(z²/2)` is nondecreasing. -/
theorem monotone_mul_exp_sq_div_two : Monotone fun z : ℝ => z * Real.exp (z ^ 2 / 2) := by
  have hd (z : ℝ) : HasDerivAt (fun z : ℝ => z * Real.exp (z ^ 2 / 2))
      (Real.exp (z ^ 2 / 2) * (1 + z ^ 2)) z := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) z z := by
      have h := (hasDerivAt_pow 2 z).div_const 2
      convert h using 1
      norm_num
    have h := (hasDerivAt_id z).mul h1.exp
    convert h using 1
    · rfl
    · simp only [id]
      ring
  exact monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv]; positivity)

/-- The square of the slope of the inverse profile is `4π exp(K²/2)`. -/
theorem gaussianQuantileSlope_sq (y : ℝ) :
    gaussianQuantileSlope y ^ 2 = 4 * Real.pi * Real.exp (gaussianQuantileReal y ^ 2 / 2) := by
  unfold gaussianQuantileSlope
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The slope of the inverse profile has derivative `(K/2) (K')²` on `(0, 1)`. -/
theorem hasDerivAt_gaussianQuantileSlope {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianQuantileSlope
      (gaussianQuantileReal y / 2 * gaussianQuantileSlope y ^ 2) y := by
  have hK := hasDerivAt_gaussianQuantileReal_slope hy
  have h := (((hK.pow 2).div_const 4).exp).const_mul (Real.sqrt (4 * Real.pi))
  have he : gaussianQuantileReal y / 2 * gaussianQuantileSlope y ^ 2 =
      Real.sqrt (4 * Real.pi) * (Real.exp (gaussianQuantileReal y ^ 2 / 4) *
        ((2 : ℕ) * gaussianQuantileReal y ^ (2 - 1) * gaussianQuantileSlope y / 4)) := by
    unfold gaussianQuantileSlope
    push_cast
    ring
  rw [he]
  exact h

/-- The slope of the inverse profile has a nondecreasing derivative on `(0, 1)`. -/
theorem monotoneOn_deriv_gaussianQuantileSlope :
    MonotoneOn (fun y => gaussianQuantileReal y / 2 * gaussianQuantileSlope y ^ 2) (Ioo 0 1) := by
  intro a ha b hb hab
  have hK := monotoneOn_gaussianQuantileReal ha hb hab
  have hm := monotone_mul_exp_sq_div_two hK
  simp only [gaussianQuantileSlope_sq]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left hm hpi
  calc gaussianQuantileReal a / 2 * (4 * Real.pi * Real.exp (gaussianQuantileReal a ^ 2 / 2))
      = 2 * Real.pi * (gaussianQuantileReal a * Real.exp (gaussianQuantileReal a ^ 2 / 2)) := by
        ring
    _ ≤ 2 * Real.pi * (gaussianQuantileReal b * Real.exp (gaussianQuantileReal b ^ 2 / 2)) :=
        this
    _ = gaussianQuantileReal b / 2 * (4 * Real.pi * Real.exp (gaussianQuantileReal b ^ 2 / 2)) := by
        ring

/-! ### The two gap bounds -/

/-- Central gaps of the inverse profile are controlled by the full gap: for `0 < v ≤ u < 1`,
`m = (u + v)/2`, `h = (u - v)/2` and `0 ≤ l ≤ 1`,
`K(m + l h) - K(m - l h) ≤ l (K(u) - K(v))`. This is convexity of `K'`. -/
theorem quantile_central_gap_le {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hu : u < 1) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    gaussianQuantileReal ((u + v) / 2 + l * ((u - v) / 2)) -
        gaussianQuantileReal ((u + v) / 2 - l * ((u - v) / 2)) ≤
      l * (gaussianQuantileReal u - gaussianQuantileReal v) := by
  set m := (u + v) / 2 with hm
  set h := (u - v) / 2 with hh
  have h0 : 0 ≤ h := by rw [hh]; linarith
  have memP (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : m + c * h ∈ Ioo (0 : ℝ) 1 := by
    have : c * h ≤ h := mul_le_of_le_one_left h0 hc.2
    constructor <;> nlinarith [mul_nonneg hc.1 h0]
  have memM (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : m - c * h ∈ Ioo (0 : ℝ) 1 := by
    have : c * h ≤ h := mul_le_of_le_one_left h0 hc.2
    constructor <;> nlinarith [mul_nonneg hc.1 h0]
  have hP (c : ℝ) : HasDerivAt (fun c : ℝ => m + c * h) h c := by
    simpa using ((hasDerivAt_id c).mul_const h).const_add m
  have hM (c : ℝ) : HasDerivAt (fun c : ℝ => m - c * h) (-h) c := by
    simpa using ((hasDerivAt_id c).mul_const h).const_sub m
  -- the gap function `Δ`, its derivative `h S`, and the derivative of `S`
  set Δ := fun c : ℝ => gaussianQuantileReal (m + c * h) - gaussianQuantileReal (m - c * h)
    with hΔdef
  set S := fun c : ℝ => gaussianQuantileSlope (m + c * h) + gaussianQuantileSlope (m - c * h)
    with hSdef
  have hΔ (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : HasDerivAt Δ (h * S c) c := by
    have h1 := (hasDerivAt_gaussianQuantileReal_slope (memP c hc)).comp c (hP c)
    have h2 := (hasDerivAt_gaussianQuantileReal_slope (memM c hc)).comp c (hM c)
    have he : h * S c = gaussianQuantileSlope (m + c * h) * h -
        gaussianQuantileSlope (m - c * h) * -h := by
      rw [hSdef]
      ring
    rw [he]
    exact h1.sub h2
  have hS (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
      HasDerivAt S (h * (gaussianQuantileReal (m + c * h) / 2 *
          gaussianQuantileSlope (m + c * h) ^ 2 -
        gaussianQuantileReal (m - c * h) / 2 * gaussianQuantileSlope (m - c * h) ^ 2)) c := by
    have h1 := (hasDerivAt_gaussianQuantileSlope (memP c hc)).comp c (hP c)
    have h2 := (hasDerivAt_gaussianQuantileSlope (memM c hc)).comp c (hM c)
    have he : h * (gaussianQuantileReal (m + c * h) / 2 * gaussianQuantileSlope (m + c * h) ^ 2 -
        gaussianQuantileReal (m - c * h) / 2 * gaussianQuantileSlope (m - c * h) ^ 2) =
        gaussianQuantileReal (m + c * h) / 2 * gaussianQuantileSlope (m + c * h) ^ 2 * h +
        gaussianQuantileReal (m - c * h) / 2 * gaussianQuantileSlope (m - c * h) ^ 2 * -h := by
      ring
    rw [he]
    exact h1.add h2
  have hSmono : MonotoneOn S (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun c hc => (hS c hc).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun c hc => (hS c (Ioo_subset_Icc_self hc)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro c hc
      rw [(hS c (Ioo_subset_Icc_self hc)).deriv]
      have hle : m - c * h ≤ m + c * h := by nlinarith [mul_nonneg hc.1.le h0]
      have := monotoneOn_deriv_gaussianQuantileSlope (memM c (Ioo_subset_Icc_self hc))
        (memP c (Ioo_subset_Icc_self hc)) hle
      exact mul_nonneg h0 (sub_nonneg.mpr this)
  have hconv : ConvexOn ℝ (Icc 0 1) Δ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (fun c hc => (hΔ c hc).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun c hc => (hΔ c (Ioo_subset_Icc_self hc)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [(hΔ a (Ioo_subset_Icc_self ha)).deriv, (hΔ b (Ioo_subset_Icc_self hb)).deriv]
      exact mul_le_mul_of_nonneg_left
        (hSmono (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab) h0
  have hc := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp)
    (show 0 ≤ 1 - l by linarith) hl0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hΔdef, zero_mul, add_zero, sub_zero,
    sub_self, one_mul] at hc
  have hu' : m + h = u := by rw [hm, hh]; ring
  have hv' : m - h = v := by rw [hm, hh]; ring
  rw [hu', hv'] at hc
  linarith

/-- The mixture gap is at most the quantile gap of the weights: for `0 < v ≤ u < 1` and
`1/2 ≤ p < 1`, `K(v + p (u - v)) - K(v + (1 - p)(u - v)) ≤ K(p) - K(1 - p)`. This is
concavity of the isoperimetric profile. -/
theorem quantile_mixture_gap_le {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) (hu : u < 1) {p : ℝ}
    (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    gaussianQuantileReal (v + p * (u - v)) - gaussianQuantileReal (v + (1 - p) * (u - v)) ≤
      gaussianQuantileReal p - gaussianQuantileReal (1 - p) := by
  set w := u - v with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw1 : w < 1 := by rw [hw]; linarith
  have mem (x : ℝ) : v + w * gaussianProfile x ∈ Ioo (0 : ℝ) 1 := by
    have h0 := gaussianProfile_mem_Ioo x
    constructor
    · nlinarith [mul_nonneg hw0 h0.1.le]
    · nlinarith [mul_le_mul_of_nonneg_left h0.2.le hw0]
  set g := fun x : ℝ => gaussianQuantileReal (v + w * gaussianProfile x)
  have hg (x : ℝ) : HasDerivAt g
      (gaussianQuantileSlope (v + w * gaussianProfile x) * (w * gaussianDensity x)) x := by
    have h := ((hasDerivAt_gaussianProfile_density x).const_mul w).const_add v
    exact (hasDerivAt_gaussianQuantileReal_slope (mem x)).comp x h
  have hbound (x : ℝ) :
      gaussianQuantileSlope (v + w * gaussianProfile x) * (w * gaussianDensity x) ≤ 1 := by
    rw [gaussianQuantileSlope_eq_inv, inv_mul_le_iff₀ (gaussianIsoperimetric_pos _), mul_one]
    rcases hw0.eq_or_lt with hw0' | hw0'
    · rw [← hw0', zero_mul]
      exact (gaussianIsoperimetric_pos _).le
    have hz : v / (1 - w) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos hv (by linarith)
      · rw [div_lt_one (by linarith)]
        rw [hw]
        linarith
    have hc := concaveOn_gaussianIsoperimetric.2 hz (gaussianProfile_mem_Ioo x)
      (show 0 ≤ 1 - w by linarith) hw0 (by ring)
    simp only [smul_eq_mul, gaussianIsoperimetric_gaussianProfile] at hc
    have he : (1 - w) * (v / (1 - w)) + w * gaussianProfile x = v + w * gaussianProfile x := by
      rw [mul_div_cancel₀ v (show (1 - w) ≠ 0 by linarith)]
    rw [he] at hc
    have := mul_nonneg (show 0 ≤ 1 - w by linarith) (gaussianIsoperimetric_pos (v / (1 - w))).le
    linarith
  have hdiff : Differentiable ℝ g := fun x => (hg x).differentiableAt
  have hle : gaussianQuantileReal (1 - p) ≤ gaussianQuantileReal p :=
    monotoneOn_gaussianQuantileReal ⟨by linarith, by linarith⟩ ⟨by linarith, hp1⟩ (by linarith)
  have hmain := image_sub_le_mul_sub_of_deriv_le hdiff
    (fun x => by rw [(hg x).deriv]; exact hbound x) hle
  simp only [g, gaussianProfile_gaussianQuantileReal (show p ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith, hp1⟩),
    gaussianProfile_gaussianQuantileReal (show 1 - p ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩), one_mul] at hmain
  rw [mul_comm p w, mul_comm (1 - p) w]
  exact hmain

/-! ### A numerical quantile bound -/

/-- The profile density at `1` is at least `1/5`. -/
theorem one_fifth_le_gaussianDensity_one :
    1 / 5 ≤ (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 ^ 2) / 4) := by
  have hexp : 3 / 4 ≤ Real.exp (-(1 ^ 2) / 4) := by
    have := Real.add_one_le_exp (-(1 ^ 2) / 4)
    norm_num at this ⊢
    linarith
  have hsqrt : Real.sqrt (4 * Real.pi) ≤ 15 / 4 := by
    calc Real.sqrt (4 * Real.pi) ≤ Real.sqrt ((15 / 4) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_d2])
      _ = 15 / 4 := Real.sqrt_sq (by norm_num)
  have hpos : 0 < Real.sqrt (4 * Real.pi) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith

/-- The profile at `1` is at least `7/10`. -/
theorem seven_tenths_le_gaussianProfile_one : 7 / 10 ≤ gaussianProfile 1 := by
  have h := mul_sub_le_gaussianProfile_sub (R := 1) (x := 0) (y := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [gaussianProfile_zero] at h
  linarith [one_fifth_le_gaussianDensity_one]

/-- The profile at `-1` is at most `3/10`. -/
theorem gaussianProfile_neg_one_le_three_tenths : gaussianProfile (-1) ≤ 3 / 10 := by
  have h := mul_sub_le_gaussianProfile_sub (R := 1) (x := -1) (y := 0)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [gaussianProfile_zero] at h
  linarith [one_fifth_le_gaussianDensity_one]

/-- For weights `1/2 ≤ p ≤ 7/10`, the quantile gap `K(p) - K(1 - p)` is at most `2`. -/
theorem quantile_gap_le_two {p : ℝ} (hp : 1 / 2 ≤ p) (hp7 : p ≤ 7 / 10) :
    gaussianQuantileReal p - gaussianQuantileReal (1 - p) ≤ 2 := by
  have h1 : gaussianQuantileReal p ≤ 1 := by
    have := monotoneOn_gaussianQuantileReal (show p ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩) (gaussianProfile_mem_Ioo 1)
      (hp7.trans seven_tenths_le_gaussianProfile_one)
    rwa [gaussianQuantileReal_gaussianProfile] at this
  have h2 : -1 ≤ gaussianQuantileReal (1 - p) := by
    have := monotoneOn_gaussianQuantileReal (gaussianProfile_mem_Ioo (-1))
      (show 1 - p ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (gaussianProfile_neg_one_le_three_tenths.trans (by linarith))
    rwa [gaussianQuantileReal_gaussianProfile] at this
  linarith

end Bamler
