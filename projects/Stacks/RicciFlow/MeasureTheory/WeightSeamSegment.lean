/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Recovering a weight from area ratios: the seam and the circular segment

Source page: `/geometric-measure-theory/weights.html` ("Recovering a weight from area
ratios"), section `#first`, figure `#jump`, fold-out `#segment`, and sections `#error`
and `#proof`.

The page counts the plane once where `u ≤ 0` and twice where `u > 0`; this number is the
weight `θ`, and a region `E` has mass `μ(E) = ∫_E θ dA`. The area ratio
`μ(B_r(p)) / (π r²)` of a disk centred on the plane is the average of `θ` over the disk.
This file proves the explicit calculations behind the page's readings.

* **Segment area** (fold-out `#segment`). For `-1 ≤ q ≤ 1`,
  `∫_q^1 2√(1 - x²) dx = arccos q - q √(1 - q²)`, and this is the Lebesgue area of the part
  `{(x, y) : x > q, x² + y² < 1}` of the open unit disk beyond the chord `x = q`.
  The scaled form: for `r > 0` and `-r ≤ d ≤ r`,
  `∫_d^r 2√(r² - x²) dx = r² (arccos (d/r) - (d/r) √(1 - (d/r)²))`.
  The fraction of the unit disk cut off is `F q = (arccos q - q √(1 - q²)) / π`, with
  `F 0 = 1/2`, `F 1 = 0` and `0 ≤ F q ≤ 1/2` for `0 ≤ q ≤ 1`.
* **Readings** (figure `#jump`, fold-out `#segment`). On a disk of area `π` whose smaller
  segment (area `π F`) carries weight `b` and the rest weight `a`, the mean is
  `a + F (b - a)` and the mean absolute difference from `a` is `F |b - a|`; two half disks give
  `(a + b) / 2`. With `(a, b) = (1, 2)` and `(2, 1)` these are the page's `1 + F`, `2 - F`, `F`
  and, at the seam, `3/2`. This part is algebra on the stated areas; the identification of
  those areas with the pieces of a translated, scaled disk is not proved here.
* **No central value at the seam** (section `#error`). For every real `c`,
  `(|1 - c| + |2 - c|) / 2 ≥ 1/2`, with equality exactly when `1 ≤ c ≤ 2`; the value
  `c = 3/2` is the seam mean yet leaves mean absolute error `1/2`.
* **Averaging inequality** (section `#proof`). For a measure `μ`, a set `B` with
  `0 < μ B < ∞`, a function `θ` integrable on `B` and a real `c`,
  `|(∫_B θ dμ) / μ(B) - c| ≤ (∫_B |θ - c| dμ) / μ(B)`; if moreover `|θ - c| ≤ ε` on `B` then
  the left side is at most `ε` (the case of a point of continuity).

The page's theorem that the area ratio tends to `θ(p)` at Lebesgue points, and the
Lebesgue differentiation theorem behind "almost every point", are not proved here.
-/

namespace RicciFlow.MeasureTheory.WeightSeamSegment

open _root_.MeasureTheory

/-- The fraction of the unit disk cut off by a chord at distance `q` from the centre,
`F q = (arccos q - q √(1 - q²)) / π` (fold-out `#segment` of the source page). For
`0 ≤ q ≤ 1` the angle `α = arccos q` is half the angle of the sector over the chord: the
sector has area `α`, the triangle on the chord has area `q √(1 - q²)`, and `π` is the area of
the unit disk (this sector-minus-triangle picture is not proved here; the area is proved
instead by integration in `integral_two_sqrt_one_sub_sq` and `volume_segment`). -/
noncomputable def segmentFraction (q : ℝ) : ℝ :=
  (Real.arccos q - q * Real.sqrt (1 - q ^ 2)) / Real.pi

/-- The defining formula of `segmentFraction`. -/
theorem segmentFraction_eq (q : ℝ) :
    segmentFraction q = (Real.arccos q - q * Real.sqrt (1 - q ^ 2)) / Real.pi := rfl

/-- **Segment area of the unit disk.** For `-1 ≤ q ≤ 1`,
`∫_q^1 2√(1 - x²) dx = arccos q - q √(1 - q²)`. The integrand `2√(1 - x²)` is the length of
the vertical chord of the unit disk at abscissa `x`. The proof uses the antiderivative
`x √(1 - x²) + arcsin x`, whose derivative `2√(1 - x²)` is computed on the open interval
`(q, 1)` only (where `1 - x² > 0`, so the square root and `arcsin` are differentiable); at the
endpoints only continuity is used. Both hypotheses `-1 ≤ q` and `q ≤ 1` are used to keep the
open interval inside `(-1, 1)` and to orient the integral. -/
theorem integral_two_sqrt_one_sub_sq {q : ℝ} (hq₁ : -1 ≤ q) (hq₂ : q ≤ 1) :
    (∫ x in q..1, 2 * Real.sqrt (1 - x ^ 2)) = Real.arccos q - q * Real.sqrt (1 - q ^ 2) := by
  have hderiv : ∀ x ∈ Set.Ioo q 1,
      HasDerivAt (fun x => x * Real.sqrt (1 - x ^ 2) + Real.arcsin x)
        (2 * Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hx₁ : -1 < x := by linarith [hx.1]
    have hx₂ : x < 1 := hx.2
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(↑2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_sub 1
    have h2 := h1.sqrt hpos.ne'
    have h3 := (hasDerivAt_id' x).mul h2
    have h4 := h3.add (Real.hasDerivAt_arcsin hx₁.ne' hx₂.ne)
    convert h4 using 1
    field_simp
    norm_num
    nlinarith [hsq]
  have hcont : ContinuousOn (fun x => x * Real.sqrt (1 - x ^ 2) + Real.arcsin x)
      (Set.Icc q 1) :=
    ((continuous_id.mul (continuous_const.sub (continuous_pow 2)).sqrt).add
      Real.continuous_arcsin).continuousOn
  have hint : IntervalIntegrable (fun x => 2 * Real.sqrt (1 - x ^ 2)) volume q 1 :=
    (continuous_const.mul (continuous_const.sub (continuous_pow 2)).sqrt).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq₂ hcont hderiv hint,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_add, Real.arcsin_one]
  ring

/-- **Segment area of a disk of radius `r`.** For `r > 0` and `-r ≤ d ≤ r`, the part of the
disk of radius `r` beyond the chord at signed distance `d` from the centre has area
`∫_d^r 2√(r² - x²) dx = r² (arccos (d/r) - (d/r) √(1 - (d/r)²))`. This is the unit case
`integral_two_sqrt_one_sub_sq` at `q = d/r` after the substitution `x = r y`; `r > 0` gives
`√(r² - r² y²) = r √(1 - y²)`, and `-r ≤ d ≤ r` gives `-1 ≤ d/r ≤ 1`. -/
theorem integral_two_sqrt_sq_sub_sq {r d : ℝ} (hr : 0 < r) (hd₁ : -r ≤ d) (hd₂ : d ≤ r) :
    (∫ x in d..r, 2 * Real.sqrt (r ^ 2 - x ^ 2)) =
      r ^ 2 * (Real.arccos (d / r) - d / r * Real.sqrt (1 - (d / r) ^ 2)) := by
  have hq₁ : -1 ≤ d / r := by rw [le_div_iff₀ hr]; linarith
  have hq₂ : d / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith
  have key : ∀ y : ℝ, 2 * Real.sqrt (r ^ 2 - (r * y) ^ 2) = r * (2 * Real.sqrt (1 - y ^ 2)) := by
    intro y
    have h : r ^ 2 - (r * y) ^ 2 = r ^ 2 * (1 - y ^ 2) := by ring
    rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    ring
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun x => 2 * Real.sqrt (r ^ 2 - x ^ 2)) (a := d / r) (b := 1) hr.ne'
  simp only [key, intervalIntegral.integral_const_mul, integral_two_sqrt_one_sub_sq hq₁ hq₂,
    mul_div_cancel₀ _ hr.ne', mul_one, smul_eq_mul] at hsub
  have hr0 := hr.ne'
  rw [intervalIntegral.integral_const_mul]
  calc 2 * ∫ x in d..r, Real.sqrt (r ^ 2 - x ^ 2)
      = r * (r⁻¹ * (2 * ∫ x in d..r, Real.sqrt (r ^ 2 - x ^ 2))) := by field_simp
    _ = r ^ 2 * (Real.arccos (d / r) - d / r * Real.sqrt (1 - (d / r) ^ 2)) := by
      rw [← hsub]
      ring

/-- **Lebesgue area of a circular segment.** For `-1 ≤ q ≤ 1`, the part
`{(x, y) : q < x, x² + y² < 1}` of the open unit disk beyond the chord `x = q` has Lebesgue
measure (planar area) `arccos q - q √(1 - q²)`. The set is the region between the graphs of
`-√(1 - x²)` and `√(1 - x²)` over `(q, 1)`, so its area is `∫_q^1 2√(1 - x²) dx`
(`integral_two_sqrt_one_sub_sq`, which uses both hypotheses). -/
theorem volume_segment {q : ℝ} (hq₁ : -1 ≤ q) (hq₂ : q ≤ 1) :
    volume {p : ℝ × ℝ | q < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} =
      ENNReal.ofReal (Real.arccos q - q * Real.sqrt (1 - q ^ 2)) := by
  have hg : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2) :=
    (continuous_const.sub (continuous_pow 2)).sqrt
  have hset : {p : ℝ × ℝ | q < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} =
      regionBetween (fun x => -Real.sqrt (1 - x ^ 2)) (fun x => Real.sqrt (1 - x ^ 2))
        (Set.Ioo q 1) := by
    ext ⟨x, y⟩
    change (q < x ∧ x ^ 2 + y ^ 2 < 1) ↔
      (x ∈ Set.Ioo q 1 ∧ y ∈ Set.Ioo (-Real.sqrt (1 - x ^ 2)) (Real.sqrt (1 - x ^ 2)))
    rw [Set.mem_Ioo, Set.mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg y), sq_abs]
    constructor
    · rintro ⟨hqx, hxy⟩
      refine ⟨⟨hqx, ?_⟩, by linarith⟩
      nlinarith [sq_nonneg y]
    · rintro ⟨⟨hqx, _⟩, hy⟩
      exact ⟨hqx, by linarith⟩
  rw [hset, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral (f := fun x => -Real.sqrt (1 - x ^ 2))
      (hg.neg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo
      (fun x _ => neg_le_self (Real.sqrt_nonneg _)),
    ← integral_two_sqrt_one_sub_sq hq₁ hq₂, intervalIntegral.integral_of_le hq₂,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

/-- **Values of the segment fraction.** `F 0 = 1/2` (a chord through the centre cuts the
disk in half), `F 1 = 0` (a tangent chord cuts off nothing), and `0 ≤ F q ≤ 1/2` for
`0 ≤ q ≤ 1`. Nonnegativity comes from `integral_two_sqrt_one_sub_sq`, an integral of a
nonnegative function (this uses `q ≤ 1`); the upper bound uses `arccos q ≤ π/2` and
`q √(1 - q²) ≥ 0`, both from `0 ≤ q`. -/
theorem segmentFraction_values :
    segmentFraction 0 = 1 / 2 ∧ segmentFraction 1 = 0 ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ segmentFraction q ∧ segmentFraction q ≤ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [segmentFraction, Real.arccos_zero, zero_mul, sub_zero]
    rw [div_eq_iff Real.pi_ne_zero]
    ring
  · simp [segmentFraction]
  · intro q hq₀ hq₁
    have hint := integral_two_sqrt_one_sub_sq (by linarith) hq₁
    have hnn : 0 ≤ ∫ x in q..1, 2 * Real.sqrt (1 - x ^ 2) :=
      intervalIntegral.integral_nonneg hq₁ (fun x _ => by positivity)
    have harc : Real.arccos q ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hq₀
    have hqs : 0 ≤ q * Real.sqrt (1 - q ^ 2) := mul_nonneg hq₀ (Real.sqrt_nonneg _)
    rw [segmentFraction]
    constructor
    · exact div_nonneg (by linarith) Real.pi_pos.le
    · rw [div_le_iff₀ Real.pi_pos]
      linarith

/-- **Disk means for a two-valued weight.** Normalize the disk to area `π`, let the smaller
segment have area `π F` and weight `b`, and the rest area `π - π F` and weight `a`. Then the
mean weight is `a + F (b - a)`, and the mean of `|θ - a|` (the absolute difference from the
central value `a`) is `F |b - a|`. For two half disks of area `π/2` each, the mean is
`(a + b) / 2`. This is algebra on the stated areas, valid for every real `F`. -/
theorem disk_readings (a b F : ℝ) :
    ((Real.pi - Real.pi * F) * a + Real.pi * F * b) / Real.pi = a + F * (b - a) ∧
      ((Real.pi - Real.pi * F) * |a - a| + Real.pi * F * |b - a|) / Real.pi = F * |b - a| ∧
      (Real.pi / 2 * a + Real.pi / 2 * b) / Real.pi = (a + b) / 2 := by
  have hπ := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hπ]
    ring
  · rw [sub_self, abs_zero, div_eq_iff hπ]
    ring
  · rw [div_eq_iff hπ]
    ring

/-- **The page's readings for the weight one, then two** (figure `#jump`, fold-out
`#segment`). Centre on the weight-one side (smaller segment of weight `2`): mean `1 + F`.
Centre on the weight-two side (smaller segment of weight `1`): mean `2 - F`. In both cases
the mean absolute difference from the central weight is `F`. Centre on the seam: mean
`3/2`. These are `disk_readings` with `(a, b) = (1, 2)` and `(2, 1)`. -/
theorem disk_readings_one_two (F : ℝ) :
    ((Real.pi - Real.pi * F) * 1 + Real.pi * F * 2) / Real.pi = 1 + F ∧
      ((Real.pi - Real.pi * F) * 2 + Real.pi * F * 1) / Real.pi = 2 - F ∧
      ((Real.pi - Real.pi * F) * |1 - 1| + Real.pi * F * |2 - 1|) / Real.pi = F ∧
      ((Real.pi - Real.pi * F) * |2 - 2| + Real.pi * F * |1 - 2|) / Real.pi = F ∧
      (Real.pi / 2 * 1 + Real.pi / 2 * 2) / Real.pi = 3 / 2 := by
  obtain ⟨h1, h2, h3⟩ := disk_readings 1 2 F
  obtain ⟨h4, h5, -⟩ := disk_readings 2 1 F
  refine ⟨h1.trans (by ring), h4.trans (by ring), h2.trans (by norm_num),
    h5.trans (by norm_num), h3.trans (by norm_num)⟩

/-- **No central value works at the seam** (section `#error`). A disk centred on the seam is
half weight `1` and half weight `2`, so its mean absolute error from a candidate central value
`c` is `(|1 - c| + |2 - c|) / 2`. By the triangle inequality this is at least `1/2` for every
real `c`. -/
theorem half_le_seam_error (c : ℝ) : 1 / 2 ≤ (|1 - c| + |2 - c|) / 2 := by
  rcases abs_cases (1 - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (2 - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- **Equality case at the seam.** The seam mean absolute error `(|1 - c| + |2 - c|) / 2`
equals its minimum `1/2` exactly when `1 ≤ c ≤ 2`. -/
theorem seam_error_eq_half_iff (c : ℝ) :
    (|1 - c| + |2 - c|) / 2 = 1 / 2 ↔ 1 ≤ c ∧ c ≤ 2 := by
  constructor
  · intro h
    rcases abs_cases (1 - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (2 - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> constructor <;> linarith
  · rintro ⟨ha, hb⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- **The value `3/2` at the seam** (figure `#jump`, section `#error`). The seam mean is
`(1 + 2)/2 = 3/2`,
yet the mean absolute error from `3/2` is `(|1 - 3/2| + |2 - 3/2|)/2 = 1/2`: the average
recovers the assigned value `3/2`, the absolute-error test does not. -/
theorem seam_three_halves :
    ((1 : ℝ) + 2) / 2 = 3 / 2 ∧ (|(1 : ℝ) - 3 / 2| + |2 - 3 / 2|) / 2 = 1 / 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]
  norm_num

/-- **Averaging inequality** (section `#proof`). Let `μ` be a measure, `B` a set with
`μ B ≠ 0` and `μ B ≠ ∞`, `θ` integrable on `B`, and `c` real. Then the average of `θ` over
`B` differs from `c` by at most the mean absolute error:
`|(∫_B θ dμ) / μ(B) - c| ≤ (∫_B |θ - c| dμ) / μ(B)`.
Here `μ(B)` is `μ.real B`, positive by the two hypotheses on `μ B`. The proof writes
`c = (∫_B c dμ) / μ(B)` (finite measure, so the constant is integrable on `B`), subtracts
under the integral (integrability of `θ`), and uses `|∫ f| ≤ ∫ |f|`. -/
theorem abs_setAverage_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    {θ : α → ℝ} (c : ℝ) (hB₀ : μ B ≠ 0) (hB : μ B ≠ ⊤) (hθ : IntegrableOn θ B μ) :
    |(∫ x in B, θ x ∂μ) / μ.real B - c| ≤ (∫ x in B, |θ x - c| ∂μ) / μ.real B := by
  have hpos : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hB₀ hB
  have hsub : (∫ x in B, θ x ∂μ) / μ.real B - c = (∫ x in B, (θ x - c) ∂μ) / μ.real B := by
    rw [integral_sub hθ (integrableOn_const hB), setIntegral_const, smul_eq_mul]
    field_simp
  rw [hsub, abs_div, abs_of_pos hpos]
  gcongr
  exact abs_integral_le_integral_abs

/-- **Averaging at a point of continuity** (section `#proof`). Under the hypotheses of
`abs_setAverage_sub_le`, if `|θ x - c| ≤ ε` for every `x ∈ B`, then
`|(∫_B θ dμ) / μ(B) - c| ≤ ε`. The pointwise bound integrates to
`∫_B |θ - c| dμ ≤ ε μ(B)` because `μ B` is finite. -/
theorem abs_setAverage_sub_le_of_forall {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} {θ : α → ℝ} {c ε : ℝ} (hB₀ : μ B ≠ 0) (hB : μ B ≠ ⊤)
    (hθ : IntegrableOn θ B μ) (hε : ∀ x ∈ B, |θ x - c| ≤ ε) :
    |(∫ x in B, θ x ∂μ) / μ.real B - c| ≤ ε := by
  have hpos : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hB₀ hB
  refine (abs_setAverage_sub_le c hB₀ hB hθ).trans ?_
  rw [div_le_iff₀ hpos]
  have hbound := norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hB)
    (f := fun x => |θ x - c|) (C := ε) (fun x hx => by simpa using hε x hx)
  rw [Real.norm_eq_abs] at hbound
  exact (le_abs_self _).trans hbound

end RicciFlow.MeasureTheory.WeightSeamSegment
