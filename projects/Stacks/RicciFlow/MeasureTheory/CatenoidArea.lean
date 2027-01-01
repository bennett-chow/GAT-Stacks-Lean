/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.TwoCatenoids
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The area of a catenoid against the two flat disks

Source: DG Stacks, geometric measure theory, "Stable but not least area"
(`/threetheorems/geometric-measure-theory/catenoid-area.html`, sections `#calculation`,
`#theorem`, `#tube`, `#branches`).

**Catenoid area.** The catenoid with neck radius `a > 0` is the surface of revolution of
`r(x) = a cosh(x/a)` about the `x`-axis. Its area element is
`2π r √(1 + r'²) dx = 2π a cosh²(x/a) dx`, and with `s = x/a` the piece over `|x| ≤ a h` has area
`A = 2π a² ∫_{-h}^{h} cosh² s ds = 2π a² (h + sinh h cosh h)` (`catArea_eq_integral`; the
antiderivative of `cosh² s` is `s/2 + sinh s cosh s/2`). The geometric range is `a > 0` and
`h > 0` (a neck and two distinct rings). The Lean identity is the algebraic value of an oriented
interval integral and holds for every `a ≠ 0` and signed `h`; for `a = 1`, `h = -1` it is
negative, so it is an area only in the geometric range.

**The disk competitor.** The two boundary circles have radius `R = a cosh h`; the two flat disks
they bound have total area `B = 2π R² = 2π a² cosh² h` (`diskArea`). Since
`cosh h - sinh h = e^{-h}`,
`(A - B)/(2π a²) = h + sinh h cosh h - cosh² h = h - (1 + e^{-2h})/2 =: k(h)`
(`catArea_sub_diskArea`).

**The equal-area threshold.** `k' = 1 + e^{-2h} > 0`, `k(1/2) = -e^{-1}/2 < 0` and
`k(1) = (1 - e^{-2})/2 > 0`, so `k` has exactly one zero `h₀` (`hZero`), with `1/2 < h₀ < 1` and
`2h₀ = 1 + e^{-2h₀}`; the catenoid has less area than the disks iff `h < h₀`
(`catArea_lt_diskArea_iff`). Moreover `h₀ < 1 < h*`, where `h*` is the positive root of
`h tanh h = 1` from `TwoCatenoids` (at `h = 1`, `cosh 1 - sinh 1 = e^{-1} > 0`). The numerical
values `h₀ ≈ 0.6392` and `h* ≈ 1.1997` are not proved here; only `1/2 < h₀ < 1 < h*` is.

**The area ratio.** For rings of radius one (`a = 1/cosh h`) the ratio is
`F(h) = A/B = tanh h + h sech² h`, and `F - 1 = k sech² h`. Its derivative is
`F' = 2 sech² h (1 - h tanh h) = 2 sech h · φ'(h)` with `φ(h) = h / cosh h` the half-gap of
`TwoCatenoids`. So `F` increases on `[0, h*]`, decreases on `[h*, ∞)`, has maximum
`F(h*) = h*` and tends to `1` (`areaRatio_shape`). For `h₀ < h ≤ h*` the catenoid is therefore
larger than the disk pair. Their stability is not proved here. The companion module (#393)
supplies the second-variation computation, and at the endpoint `h = h*` only one null Jacobi
field; nonnegativity of the second variation for all variations at equality and the angular
argument are further steps of the written stability proof, not proved here either.

**The thin tube.** If the disk pair has area `B < A`, removing two small disks of radius `b`
and joining the holes by a cylinder of radius `b` and length `2d` gives an annulus of area
`B - 2π b² + 4π b d` (`tubeArea`). It stays below `(A + B)/2 < A` once `b < (A - B)/(8π d)`
(`tubeArea_lt`), and such a `b` below any given rim radius exists (`exists_tubeArea_lt`).
Only this area count is proved; the smoothing of the corners (`#corners`) is not proved here.
The radius bound is needed even for a tube that fits inside the rim: for `a = h = d = b = 1`,
`b < cosh 1 = R`, the disks save `A - B = π (1 - e^{-2})`, but the tube adds `4π b d - 2π b² = 2π`
(checks file).
-/

namespace RicciFlow.MeasureTheory.CatenoidArea

open Real Set Filter RicciFlow.MeasureTheory.TwoCatenoids

/-- Area of the catenoid `r(x) = a cosh(x/a)` over `|x| ≤ a h`:
`A = 2π a² (h + sinh h cosh h)`. Here `a` is the neck radius and `h` the half-length measured
in units of `a`. -/
noncomputable def catArea (a h : ℝ) : ℝ :=
  2 * Real.pi * a ^ 2 * (h + Real.sinh h * Real.cosh h)

/-- Total area `B = 2π R²` of the two flat disks spanning the boundary circles, whose radius is
`R = a cosh h`. -/
noncomputable def diskArea (a h : ℝ) : ℝ := 2 * Real.pi * (a * Real.cosh h) ^ 2

/-- The normalized area excess `k(h) = h - (1 + e^{-2h})/2 = (A - B)/(2π a²)`. It is negative
exactly when the catenoid beats the disks. -/
noncomputable def areaGap (h : ℝ) : ℝ := h - (1 + Real.exp (-2 * h)) / 2

/-- The equal-area threshold `h₀`, chosen as a zero of `k`; the zero exists, is unique and lies
in `(1/2, 1)` (`areaGap_threshold`). Its value `≈ 0.6392` is not proved here. -/
noncomputable def hZero : ℝ := Classical.epsilon fun h : ℝ => areaGap h = 0

/-- The area ratio `F(h) = A/B = tanh h + h / cosh² h` for rings of radius one. -/
noncomputable def areaRatio (h : ℝ) : ℝ := Real.tanh h + h / Real.cosh h ^ 2

/-- Area of the tube competitor: the disk pair of area `B`, minus two disks of radius `b`, plus
the cylinder of radius `b` and length `2d` joining the holes (lateral area `2π b · 2d`). -/
noncomputable def tubeArea (B b d : ℝ) : ℝ :=
  B - 2 * Real.pi * b ^ 2 + 4 * Real.pi * b * d

/-- The antiderivative `s/2 + sinh s cosh s / 2` of `cosh² s`; its derivative
`1/2 + (cosh² s + sinh² s)/2` equals `cosh² s` by `cosh² - sinh² = 1`. -/
theorem hasDerivAt_cosh_sq_primitive (s : ℝ) :
    HasDerivAt (fun x : ℝ => x / 2 + Real.sinh x * Real.cosh x / 2) (Real.cosh s ^ 2) s := by
  refine (((hasDerivAt_id' (x := s)).div_const 2).add
    (((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cosh s)).div_const 2)).congr_deriv ?_
  linear_combination (-1 / 2 : ℝ) * Real.cosh_sq s

/-- `∫_{-h}^{h} cosh² s ds = h + sinh h cosh h`, by the fundamental theorem of calculus. -/
theorem integral_cosh_sq (h : ℝ) :
    ∫ s in (-h)..h, Real.cosh s ^ 2 = h + Real.sinh h * Real.cosh h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_cosh_sq_primitive x)
    ((Real.continuous_cosh.pow 2).intervalIntegrable _ _)]
  simp only [Real.sinh_neg, Real.cosh_neg]
  ring

/-- The area of the catenoid. First, `∫_{-h}^{h} cosh² s ds = h + sinh h cosh h`. Second, for
`a ≠ 0` the area of revolution `∫ 2π r √(1 + r'²) dx` of `r(x) = a cosh(x/a)` over
`|x| ≤ a h` equals `catArea a h`: `√(1 + sinh²) = cosh`, and the substitution `s = x/a`
(which needs `a ≠ 0`) gives `2π a² ∫_{-h}^{h} cosh² s ds`. -/
theorem catArea_eq_integral :
    (∀ h : ℝ, ∫ s in (-h)..h, Real.cosh s ^ 2 = h + Real.sinh h * Real.cosh h) ∧
    (∀ a h : ℝ, a ≠ 0 →
      ∫ x in (-(a * h))..(a * h),
          2 * Real.pi * (a * Real.cosh (x / a)) * √(1 + Real.sinh (x / a) ^ 2) =
        catArea a h) := by
  refine ⟨integral_cosh_sq, fun a h ha => ?_⟩
  have hf : ∀ x : ℝ, 2 * Real.pi * (a * Real.cosh (x / a)) * √(1 + Real.sinh (x / a) ^ 2) =
      2 * Real.pi * a * Real.cosh (x / a) ^ 2 := fun x => by
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
    ring
  have key := intervalIntegral.integral_comp_div (fun s => Real.cosh s ^ 2) ha
    (a := -(a * h)) (b := a * h)
  simp only [smul_eq_mul] at key
  rw [neg_div, mul_div_cancel_left₀ h ha] at key
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul, key, integral_cosh_sq, catArea]
  ring

/-- `h + sinh h cosh h - cosh² h = k(h)`: indeed `cosh² - sinh cosh = cosh · e^{-h}
= (1 + e^{-2h})/2`. -/
theorem add_sinh_mul_cosh_sub_cosh_sq (h : ℝ) :
    h + Real.sinh h * Real.cosh h - Real.cosh h ^ 2 = areaGap h := by
  have e1 : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-2 * h) = Real.exp (-h) * Real.exp (-h) := by
    rw [← Real.exp_add]; ring_nf
  rw [areaGap, Real.cosh_eq, Real.sinh_eq, e2]
  linear_combination (-1 / 2 : ℝ) * e1

/-- The area excess of the catenoid over the disk pair, normalized by `2π a²`, is
`k(h) = h - (1 + e^{-2h})/2`. The hypothesis `a ≠ 0` makes the normalization nonzero. -/
theorem catArea_sub_diskArea (a h : ℝ) (ha : a ≠ 0) :
    (catArea a h - diskArea a h) / (2 * Real.pi * a ^ 2) = areaGap h := by
  have hP : 2 * Real.pi * a ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 ha)
  rw [div_eq_iff hP, ← add_sinh_mul_cosh_sub_cosh_sq, catArea, diskArea]
  ring

/-- `k'(h) = 1 + e^{-2h}`. -/
theorem hasDerivAt_areaGap (h : ℝ) : HasDerivAt areaGap (1 + Real.exp (-2 * h)) h := by
  have h1 : HasDerivAt (fun x : ℝ => -2 * x) (-2) h :=
    ((hasDerivAt_id' (x := h)).const_mul (-2 : ℝ)).congr_deriv (mul_one _)
  refine ((hasDerivAt_id' (x := h)).sub ((h1.exp.const_add 1).div_const 2)).congr_deriv ?_
  ring

/-- `k` is strictly increasing on all of `ℝ`, since `k' = 1 + e^{-2h} > 0`. -/
theorem areaGap_strictMono : StrictMono areaGap :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_areaGap x).deriv]
    positivity

/-- `k(1/2) = -e^{-1}/2`. -/
theorem areaGap_half : areaGap (1 / 2) = -Real.exp (-1) / 2 := by
  rw [areaGap, show (-2 : ℝ) * (1 / 2) = -1 by norm_num]
  ring

/-- `k(1) = (1 - e^{-2})/2`. -/
theorem areaGap_one : areaGap 1 = (1 - Real.exp (-2)) / 2 := by
  rw [areaGap, mul_one]
  ring

/-- `k(1/2) < 0 < k(1)`. -/
theorem areaGap_half_neg_one_pos : areaGap (1 / 2) < 0 ∧ 0 < areaGap 1 := by
  have he : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  rw [areaGap_half, areaGap_one]
  constructor
  · have := Real.exp_pos (-1)
    linarith
  · linarith

/-- `k` has a zero in `[1/2, 1]`, by the intermediate value theorem. -/
theorem exists_areaGap_eq_zero : ∃ h : ℝ, areaGap h = 0 := by
  have hc : ContinuousOn areaGap (Icc (1 / 2) 1) :=
    fun x _ => (hasDerivAt_areaGap x).continuousAt.continuousWithinAt
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hc
    (show (0 : ℝ) ∈ Icc (areaGap (1 / 2)) (areaGap 1) from
      ⟨areaGap_half_neg_one_pos.1.le, areaGap_half_neg_one_pos.2.le⟩)
  exact ⟨c, hc⟩

/-- `k(h₀) = 0`. -/
theorem areaGap_hZero : areaGap hZero = 0 :=
  Classical.epsilon_spec (p := fun h : ℝ => areaGap h = 0) exists_areaGap_eq_zero

/-- `1 < h*`: at `h = 1`, `g(1) = cosh 1 - sinh 1 = e^{-1} > 0`, while `g ≤ 0` on `[h*, ∞)`. -/
theorem one_lt_hStar : 1 < hStar := by
  have hg1 : 0 < g 1 := by
    rw [g, one_mul, Real.cosh_sub_sinh]
    exact Real.exp_pos _
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hl | he
  · linarith [g_neg_of_lt hl]
  · have := g_hStar
    rw [he] at this
    linarith

/-- The equal-area threshold. `k' = 1 + e^{-2h}`; `k` is strictly increasing; `k(0) = -1`,
`k(1/2) = -e^{-1}/2`, `k(1) = (1 - e^{-2})/2`; `k` has exactly one zero, namely `h₀`, with
`1/2 < h₀ < 1`, `2h₀ = 1 + e^{-2h₀}`, and `h₀ < h*`. -/
theorem areaGap_threshold :
    (∀ h : ℝ, HasDerivAt areaGap (1 + Real.exp (-2 * h)) h) ∧ StrictMono areaGap ∧
    areaGap 0 = -1 ∧ areaGap (1 / 2) = -Real.exp (-1) / 2 ∧
    areaGap 1 = (1 - Real.exp (-2)) / 2 ∧ (∃! h₀ : ℝ, areaGap h₀ = 0) ∧
    areaGap hZero = 0 ∧ 1 / 2 < hZero ∧ hZero < 1 ∧
    2 * hZero = 1 + Real.exp (-2 * hZero) ∧ hZero < hStar := by
  have hlt1 : hZero < 1 :=
    areaGap_strictMono.lt_iff_lt.1 (areaGap_hZero ▸ areaGap_half_neg_one_pos.2)
  refine ⟨hasDerivAt_areaGap, areaGap_strictMono, ?_, areaGap_half, areaGap_one,
    ⟨hZero, areaGap_hZero, fun y hy => areaGap_strictMono.injective
      (hy.trans areaGap_hZero.symm)⟩, areaGap_hZero,
    areaGap_strictMono.lt_iff_lt.1 (areaGap_hZero ▸ areaGap_half_neg_one_pos.1), hlt1,
    ?_, hlt1.trans one_lt_hStar⟩
  · rw [areaGap, mul_zero, Real.exp_zero]
    norm_num
  · have := areaGap_hZero
    rw [areaGap] at this
    linarith

/-- For `a ≠ 0`, the catenoid has less area than the two disks exactly when `h < h₀`. Proof:
`A - B = 2π a² k(h)` with `2π a² > 0` (this uses `a ≠ 0`), and `k` is strictly increasing
with `k(h₀) = 0`. -/
theorem catArea_lt_diskArea_iff (a h : ℝ) (ha : a ≠ 0) :
    catArea a h < diskArea a h ↔ h < hZero := by
  have ha2 : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
  have hP : 0 < 2 * Real.pi * a ^ 2 := mul_pos (by positivity) ha2
  have hd := catArea_sub_diskArea a h ha
  rw [div_eq_iff hP.ne'] at hd
  rw [← sub_neg, hd, ← areaGap_strictMono.lt_iff_lt (a := h) (b := hZero), areaGap_hZero]
  constructor
  · intro hl
    by_contra hc
    push Not at hc
    nlinarith
  · intro hl
    nlinarith

/-- `1 - h tanh h = g(h) / cosh h`, with `g(h) = cosh h - h sinh h` from `TwoCatenoids`. -/
theorem one_sub_mul_tanh (x : ℝ) : 1 - x * Real.tanh x = g x / Real.cosh x := by
  have hc := (Real.cosh_pos x).ne'
  rw [g, Real.tanh_eq_sinh_div_cosh, sub_div, div_self hc, mul_div_assoc]

/-- `F'(h) = 2 sech² h · (1 - h tanh h)`, by the quotient rule applied to
`F = sinh/cosh + h/(cosh · cosh)` and `cosh² - sinh² = 1`. -/
theorem hasDerivAt_areaRatio (h : ℝ) :
    HasDerivAt areaRatio (2 / Real.cosh h ^ 2 * (1 - h * Real.tanh h)) h := by
  have hc := (Real.cosh_pos h).ne'
  have e : areaRatio = fun x => Real.sinh x / Real.cosh x + x / (Real.cosh x * Real.cosh x) := by
    funext x
    rw [areaRatio, Real.tanh_eq_sinh_div_cosh, sq]
  have hcs : Real.cosh h * Real.cosh h - Real.sinh h * Real.sinh h = 1 := by
    linear_combination Real.cosh_sq h
  rw [e]
  refine (((Real.hasDerivAt_sinh h).div (Real.hasDerivAt_cosh h) hc).add
    ((hasDerivAt_id' (x := h)).div ((Real.hasDerivAt_cosh h).mul (Real.hasDerivAt_cosh h))
      (mul_ne_zero hc hc))).congr_deriv ?_
  rw [hcs, Real.tanh_eq_sinh_div_cosh]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `F` is continuous (it is differentiable everywhere). -/
theorem continuous_areaRatio : Continuous areaRatio :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_areaRatio x).continuousAt

/-- `tanh h → 1` as `h → ∞`, from `1 - e^{-h} ≤ tanh h ≤ 1` for all `h`
(`1 - tanh h = e^{-h}/cosh h` and `cosh h ≥ 1`). -/
theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (nhds 1) := by
  have hlow : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun x => ?_)
    (fun x => (Real.tanh_lt_one x).le)
  have hc := (Real.cosh_pos x).ne'
  have e : 1 - Real.tanh x = Real.exp (-x) / Real.cosh x := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh, sub_div, div_self hc]
  have := div_le_self (Real.exp_pos (-x)).le (Real.one_le_cosh x)
  simp only
  linarith

/-- `h / cosh² h → 0`, from `0 ≤ h / cosh² h ≤ φ(h) = h / cosh h` for `h ≥ 0` and `φ → 0`. -/
theorem tendsto_div_cosh_sq : Tendsto (fun x : ℝ => x / Real.cosh x ^ 2) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_halfGap ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg hx (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [sq, ← div_div]
    exact div_le_self (div_nonneg hx (Real.cosh_pos x).le) (Real.one_le_cosh x)

/-- The area ratio for rings of radius one (`a = 1/cosh h`). It equals `A/B`; `F - 1 = k sech²`
(so `F < 1` iff `h < h₀`); `F' = 2 sech² h (1 - h tanh h) = 2 sech h · φ'(h)`, where
`φ(h) = h / cosh h` is the half-gap; `F(h*) = h*` (from `tanh h* = 1/h*` and
`sech² = 1 - tanh²`); `F` increases strictly on `[0, h*]`, decreases strictly on `[h*, ∞)`, so
`F(h*)` is its maximum on `[0, ∞)`; and `F → 1` as `h → ∞`. -/
theorem areaRatio_shape :
    (∀ h : ℝ, catArea (Real.cosh h)⁻¹ h / diskArea (Real.cosh h)⁻¹ h = areaRatio h) ∧
    (∀ h : ℝ, areaRatio h - 1 = areaGap h / Real.cosh h ^ 2) ∧
    (∀ h : ℝ, HasDerivAt areaRatio (2 / Real.cosh h ^ 2 * (1 - h * Real.tanh h)) h) ∧
    (∀ h : ℝ, HasDerivAt areaRatio (2 * (Real.cosh h)⁻¹ * deriv halfGap h) h) ∧
    areaRatio hStar = hStar ∧ StrictMonoOn areaRatio (Icc 0 hStar) ∧
    StrictAntiOn areaRatio (Ici hStar) ∧
    (∀ h : ℝ, 0 ≤ h → areaRatio h ≤ areaRatio hStar) ∧ Tendsto areaRatio atTop (nhds 1) := by
  have hmono : StrictMonoOn areaRatio (Icc 0 hStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 hStar) continuous_areaRatio.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_areaRatio x).deriv, one_sub_mul_tanh]
    exact mul_pos (div_pos two_pos (pow_pos (Real.cosh_pos x) 2))
      (div_pos (g_pos_of_lt hx.1.le hx.2) (Real.cosh_pos x))
  have hanti : StrictAntiOn areaRatio (Ici hStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici hStar) continuous_areaRatio.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_areaRatio x).deriv, one_sub_mul_tanh]
    exact mul_neg_of_pos_of_neg (div_pos two_pos (pow_pos (Real.cosh_pos x) 2))
      (div_neg_of_neg_of_pos (g_neg_of_lt hx) (Real.cosh_pos x))
  refine ⟨fun h => ?_, fun h => ?_, hasDerivAt_areaRatio, fun h => ?_, ?_, hmono, hanti,
    fun h hh => ?_, ?_⟩
  · have hc := (Real.cosh_pos h).ne'
    have hpi := Real.pi_ne_zero
    rw [catArea, diskArea, areaRatio, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · have hc := (Real.cosh_pos h).ne'
    rw [← add_sinh_mul_cosh_sub_cosh_sq, areaRatio, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · refine (hasDerivAt_areaRatio h).congr_deriv ?_
    rw [(hasDerivAt_halfGap h).deriv]
    ring
  · have ht := hStar_spec.2
    have hc2 : Real.cosh hStar ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
    have hsq : (Real.sinh hStar / Real.cosh hStar) ^ 2 =
        (Real.cosh hStar ^ 2 - 1) / Real.cosh hStar ^ 2 := by
      rw [div_pow, Real.cosh_sq]
      ring
    have hsech : 1 / Real.cosh hStar ^ 2 = 1 - Real.tanh hStar ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, hsq, sub_div, div_self hc2]
      ring
    rw [areaRatio, div_eq_mul_one_div hStar, hsech]
    linear_combination (-Real.tanh hStar) * ht
  · rcases le_total h hStar with h' | h'
    · exact hmono.monotoneOn ⟨hh, h'⟩ ⟨hStar_spec.1.le, le_rfl⟩ h'
    · exact hanti.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h') h'
  · have := tendsto_tanh_atTop.add tendsto_div_cosh_sq
    rw [add_zero] at this
    exact this

/-- The thin tube beats the average of the two areas: if `d > 0` and
`b < (A - B)/(8π d)`, then `B - 2π b² + 4π b d < (A + B)/2`. The hypothesis on `b` bounds the
cylinder term, `4π b d < (A - B)/2` (dividing by `8π d` uses `d > 0`); the term `-2π b²` only
helps. -/
theorem tubeArea_lt (A B b d : ℝ) (hd : 0 < d) (hb : b < (A - B) / (8 * Real.pi * d)) :
    tubeArea B b d < (A + B) / 2 := by
  have hp : 0 < 8 * Real.pi * d := by positivity
  rw [lt_div_iff₀ hp] at hb
  rw [tubeArea]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg b)]

/-- A thin tube exists: if `B < A`, `d > 0` and `R > 0`, some `b` with `0 < b < R` has
`B - 2π b² + 4π b d < (A + B)/2`. Take `b = min (R/2) ((A - B)/(16π d))`; `B < A` makes it
positive and `R > 0` makes it less than `R`. -/
theorem exists_tubeArea_lt (A B d R : ℝ) (hBA : B < A) (hd : 0 < d) (hR : 0 < R) :
    ∃ b : ℝ, 0 < b ∧ b < R ∧ tubeArea B b d < (A + B) / 2 := by
  have hAB : 0 < A - B := sub_pos.2 hBA
  have hpd : 0 < Real.pi * d := mul_pos Real.pi_pos hd
  refine ⟨min (R / 2) ((A - B) / (16 * Real.pi * d)),
    lt_min (half_pos hR) (div_pos hAB (by positivity)),
    (min_le_left _ _).trans_lt (half_lt_self hR), tubeArea_lt A B _ d hd ?_⟩
  refine (min_le_right _ _).trans_lt (div_lt_div_of_pos_left hAB (by positivity) ?_)
  linarith

end RicciFlow.MeasureTheory.CatenoidArea
