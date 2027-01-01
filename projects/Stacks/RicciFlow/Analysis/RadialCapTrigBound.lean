/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The trigonometric bound behind a surface with a controlled radial Jacobi field

Source: geometric-analysis/harmonic-functions/radial-cap.html, sections `#compare`, `#trig`
and `#all`.

Along a unit-speed ray from a point of a surface, the radial Jacobi length `j(r) > 0` solves
`j'' = -K j` with `j(0) = 0`, where `K` is the Gauss curvature along the ray. Write
`h = j'/j` for the geodesic curvature of the distance circle (the radial log-derivative).

* Radial identities (`#all`). `h' = -K - h²`, and `F = -(1/2) log (j / r)` has
  `F' = -(h - 1/r)/2` and `F'' = (K + h² - 1/r²)/2`.
* Comparison identity (`#compare`). For two solutions `j₁, j₂` with curvatures `k₁, k₂`,
  `h₁(r) - h₂(r) = (∫₀ʳ (k₂ - k₁) j₁ j₂) / (j₁(r) j₂(r))`.
* The function `B(z) = 1/z² - cot² z` (`#trig`). It is strictly decreasing on `(0, π)` and
  satisfies `B(z) < 2/3` there; the constant `2/3` is the value of `B` at `0⁺` (this limit
  is not proved here; the file proves only the strict upper bound). The decisive input is
  the classical inequality `(sin z / z)³ > cos z` on `(0, π/2)`, which is exactly the
  sign of `B'`.
* Uniform estimate. If `M > 0`, `√M r < π/2` and `h ≥ √M cot(√M r)` (the radial
  log-derivative of the model surface of curvature `M`), then
  `K + h² - 1/r² ≥ K - M B(√M r)`.
* Numerics for the case split of `#all`: `B(z) > 3/5` for `0 < z ≤ 1/2`, and
  `√(11/10) · 4/3 < π/2`.

The vector-valued Wronskian and the model functions `S_k, C_k` are developed on other
branches (`WronskianPairing`, `ModelSturm`); the scalar Wronskian needed here is restated
in a few lines.
-/

namespace RicciFlow.Analysis.RadialCapTrigBound

open Real Set Filter Topology

/-- The function `B(z) = 1/z² - cot² z` of `radial-cap.html#trig`, written with
`cot z = cos z / sin z`. On `(0, π)` it is the defect `1/r² - M cot²(√M r)` of the model
surface of curvature `M`, rescaled by `M` and evaluated at `z = √M r`. -/
noncomputable def trigGap (z : ℝ) : ℝ := 1 / z ^ 2 - (Real.cos z / Real.sin z) ^ 2

/-! ### The cube inequality `(sin z / z)³ > cos z` -/

/-- On `(0, π/2)`, `sin z - z cos z > 0`; this is `tan z > z`. -/
theorem sin_sub_mul_cos_pos {z : ℝ} (h0 : 0 < z) (h1 : z < π / 2) :
    0 < sin z - z * cos z := by
  have hc : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have ht := lt_tan h0 h1
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  linarith

/-- The auxiliary function `g(z) = z (1 + 2 cos² z) - 3 sin z cos z` has derivative
`4 sin z (sin z - z cos z)`. -/
theorem hasDerivAt_cubeAux (x : ℝ) :
    HasDerivAt (fun z => z * (1 + 2 * (cos z * cos z)) - 3 * sin z * cos z)
      (4 * sin x * (sin x - x * cos x)) x := by
  have h := ((hasDerivAt_id' x).fun_mul
    ((((hasDerivAt_cos x).fun_mul (hasDerivAt_cos x)).const_mul 2).const_add 1)).fun_sub
    (((hasDerivAt_sin x).const_mul 3).fun_mul (hasDerivAt_cos x))
  convert h using 1
  linear_combination sin_sq_add_cos_sq x

/-- The auxiliary function `g(z) = z (1 + 2 cos² z) - 3 sin z cos z` is positive on
`(0, π/2)`: it vanishes at `0` and its derivative `4 sin z (sin z - z cos z)` is positive. -/
theorem cubeAux_pos {z : ℝ} (h0 : 0 < z) (h1 : z < π / 2) :
    0 < z * (1 + 2 * (cos z * cos z)) - 3 * sin z * cos z := by
  have hmono : StrictMonoOn (fun z => z * (1 + 2 * (cos z * cos z)) - 3 * sin z * cos z)
      (Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (by fun_prop :
        Continuous fun z => z * (1 + 2 * (cos z * cos z)) - 3 * sin z * cos z).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_cubeAux x).deriv]
      have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [pi_pos, hx.2])
      exact mul_pos (by positivity) (sin_sub_mul_cos_pos hx.1 hx.2)
  have := hmono ⟨le_rfl, by positivity⟩ ⟨h0.le, h1.le⟩ h0
  simpa using this

/-- The logarithm `φ(z) = 3 log sin z - 3 log z - log cos z` of `(sin z / z)³ / cos z`
has derivative `3 cot z - 3/z + tan z` on `(0, π/2)`. -/
theorem hasDerivAt_logCube {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) :
    HasDerivAt (fun z => 3 * log (sin z) - 3 * log z - log (cos z))
      (3 * (cos x / sin x) - 3 * x⁻¹ - (-sin x / cos x)) x := by
  have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos x ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).ne'
  exact ((((hasDerivAt_sin x).log hs).const_mul 3).fun_sub
    ((hasDerivAt_log h0.ne').const_mul 3)).fun_sub ((hasDerivAt_cos x).log hc)

/-- `φ(z) = 3 log sin z - 3 log z - log cos z` is strictly increasing on `(0, π/2)`:
its derivative is `g(z) / (z sin z cos z)` with `g = cubeAux > 0`. -/
theorem strictMonoOn_logCube :
    StrictMonoOn (fun z => 3 * log (sin z) - 3 * log z - log (cos z)) (Ioo 0 (π / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (hasDerivAt_logCube hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_logCube hx.1 hx.2).deriv]
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [pi_pos, hx.2])
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hx.1], hx.2⟩
    have hx0 : 0 < x := hx.1
    have hg := cubeAux_pos hx.1 hx.2
    have e : x * (sin x ^ 2 + cos x ^ 2) = x * 1 := by rw [sin_sq_add_cos_sq]
    have hnum : 0 < x * (3 * cos x * cos x + sin x * sin x) - 3 * sin x * cos x := by
      nlinarith
    have hrw : 3 * (cos x / sin x) - 3 * x⁻¹ - (-sin x / cos x) =
        (x * (3 * cos x * cos x + sin x * sin x) - 3 * sin x * cos x) /
          (x * sin x * cos x) := by
      field_simp
      ring
    rw [hrw]
    exact div_pos hnum (mul_pos (mul_pos hx0 hs) hc)

/-- Near `0`, `φ(ε) ≥ -ε²` for `0 < ε ≤ 1`: `log cos ε ≤ 0`, and
`log (sin ε / ε) ≥ 1 - ε / sin ε ≥ -ε²/3` from `sin ε > ε - ε³/6`. -/
theorem logCube_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    -ε ^ 2 ≤ 3 * log (sin ε) - 3 * log ε - log (cos ε) := by
  have hpi := pi_gt_three
  have hs : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlogc : log (cos ε) ≤ 0 := log_nonpos hc.le (cos_le_one ε)
  have hsub := sin_gt_sub_cube h0
  have hq : 0 < sin ε / ε := div_pos hs h0
  have hlog := one_sub_inv_le_log_of_pos hq
  rw [log_div hs.ne' h0.ne', inv_div] at hlog
  have hratio : ε / sin ε ≤ 1 + ε ^ 2 / 3 := by
    rw [div_le_iff₀ hs]
    nlinarith [pow_pos h0 3, pow_pos h0 5, pow_le_of_le_one h0.le h1 (by norm_num : 2 ≠ 0)]
  linarith

/-- **The cube inequality** (`radial-cap.html#trig`). For `0 < z < π/2`,
`cos z < (sin z / z)³`. Proof: `φ(z) = 3 log sin z - 3 log z - log cos z` is strictly
increasing on `(0, π/2)` and `φ(ε) ≥ -ε²` near `0`, so `φ > 0` there. -/
theorem cos_lt_sin_div_cube (z : ℝ) (h0 : 0 < z) (h1 : z < π / 2) :
    cos z < (sin z / z) ^ 3 := by
  have hpi := pi_gt_three
  set φ := fun z : ℝ => 3 * log (sin z) - 3 * log z - log (cos z) with hφ
  have hnn : ∀ w, 0 < w → w < π / 2 → 0 ≤ φ w := by
    intro w hw0 hw1
    have lim : Tendsto (fun ε : ℝ => -ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun ε : ℝ => -ε ^ 2).tendsto' 0 0 (by norm_num)).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min w 1 from lt_min hw0 one_pos)]
      with ε hε
    have hεw : ε < w := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_right _ _)).le
    exact (logCube_ge hε.1 hε1).trans
      (strictMonoOn_logCube ⟨hε.1, by linarith⟩ ⟨hw0, hw1⟩ hεw).le
  have hpos : 0 < φ z :=
    lt_of_le_of_lt (hnn (z / 2) (half_pos h0) (by linarith))
      (strictMonoOn_logCube ⟨half_pos h0, by linarith⟩ ⟨h0, h1⟩ (half_lt_self h0))
  have hs : 0 < sin z := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hq : 0 < (sin z / z) ^ 3 := by positivity
  rw [← log_lt_log_iff hc hq, log_pow, log_div hs.ne' h0.ne']
  simp only [hφ] at hpos
  push_cast
  linarith

/-! ### `B` is decreasing and below `2/3` -/

/-- The derivative of `B(z) = 1/z² - cot² z` on `(0, π)` is `-2/z³ + 2 cos z / sin³ z`. -/
theorem hasDerivAt_trigGap (z : ℝ) (h0 : 0 < z) (h1 : z < π) :
    HasDerivAt trigGap (-2 / z ^ 3 + 2 * Real.cos z / Real.sin z ^ 3) z := by
  have hs : sin z ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hz : z ≠ 0 := h0.ne'
  have h := ((hasDerivAt_const z (1 : ℝ)).fun_div ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z))
    (mul_ne_zero hz hz)).fun_sub
    (((hasDerivAt_cos z).fun_div (hasDerivAt_sin z) hs).fun_mul
      ((hasDerivAt_cos z).fun_div (hasDerivAt_sin z) hs))
  have e : -sin z * sin z - cos z * cos z = -1 := by
    linear_combination -(sin_sq_add_cos_sq z)
  convert h using 1
  · funext y
    simp only [trigGap]
    ring
  · rw [e]
    field_simp
    ring

/-- The sign of `B'` on `(0, π)`: `cos z / sin³ z < 1 / z³`. On `(0, π/2)` this is the cube
inequality; on `[π/2, π)` the cosine is `≤ 0`. -/
theorem cos_div_sin_cube_lt {z : ℝ} (h0 : 0 < z) (h1 : z < π) :
    cos z / sin z ^ 3 < 1 / z ^ 3 := by
  have hs : 0 < sin z := sin_pos_of_pos_of_lt_pi h0 h1
  rcases lt_or_ge z (π / 2) with h | h
  · rw [div_lt_iff₀ (by positivity)]
    calc cos z < (sin z / z) ^ 3 := cos_lt_sin_div_cube z h0 h
      _ = 1 / z ^ 3 * sin z ^ 3 := by ring
  · have hc : cos z ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hc (by positivity)) (by positivity)

/-- `B(z) = 1/z² - cot² z` is strictly decreasing on `(0, π)` (`radial-cap.html#trig`). -/
theorem strictAntiOn_trigGap : StrictAntiOn trigGap (Set.Ioo 0 Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (hasDerivAt_trigGap x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_trigGap x hx.1 hx.2).deriv]
    have := cos_div_sin_cube_lt hx.1 hx.2
    have e : -2 / x ^ 3 + 2 * cos x / sin x ^ 3 = 2 * (cos x / sin x ^ 3 - 1 / x ^ 3) := by
      ring
    rw [e]
    linarith

/-- Two-sided bounds for `sin` and `cos` on `[0, 1]`, from `Real.sin_bound` and `Real.cos_bound`. -/
theorem sin_cos_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x - x ^ 3 / 6 - x ^ 5 / 100 ≤ sin x ∧ sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 100 ∧
      1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ cos x ∧ cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
  have hx : |x| ≤ 1 := by rwa [abs_of_nonneg h0]
  have hs := Real.sin_bound hx
  have hc := Real.cos_bound hx
  rw [abs_of_nonneg h0] at hs hc
  have hs' := abs_le.mp hs
  have hc' := abs_le.mp hc
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Near `0`, `B(ε) ≤ 2/3 + 2ε` for `0 < ε ≤ 1`. -/
theorem trigGap_le_near_zero {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    trigGap x ≤ 2 / 3 + 2 * x := by
  have hpi := pi_gt_three
  obtain ⟨-, hsU, hcL, hcU⟩ := sin_cos_bounds h0.le h1
  have hsL := (sin_gt_sub_cube h0).le
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd1 : 0 ≤ sin x - x * cos x := (sin_sub_mul_cos_pos h0 (by linarith)).le
  have hd2 : 0 ≤ sin x + x * cos x := by positivity
  set a : ℝ := 149 / 2400 with ha
  have hP : sin x - x * cos x ≤ x ^ 3 / 3 + a * x ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_left hcL h0.le]
  have hQ : sin x + x * cos x ≤ 2 * x - 2 * x ^ 3 / 3 + a * x ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_left hcU h0.le]
  have x2 := pow_le_of_le_one h0.le h1 (by norm_num : 2 ≠ 0)
  have x3 := pow_le_of_le_one h0.le h1 (by norm_num : 3 ≠ 0)
  have x6 := pow_le_of_le_one h0.le h1 (by norm_num : 6 ≠ 0)
  have hD : 0 ≤ (2 / 3 + 2 * x) * (1 - x ^ 2 / 6) ^ 2 -
      (1 / 3 + a * x ^ 2) * (2 - 2 * x ^ 2 / 3 + a * x ^ 4) := by
    nlinarith [pow_pos h0 4, pow_pos h0 5]
  have hL : 0 ≤ x - x ^ 3 / 6 := by nlinarith
  have hsq : (x - x ^ 3 / 6) ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ hL hsL 2
  have hprod : (sin x - x * cos x) * (sin x + x * cos x) ≤
      (x ^ 3 / 3 + a * x ^ 5) * (2 * x - 2 * x ^ 3 / 3 + a * x ^ 5) :=
    mul_le_mul hP hQ hd2 (by positivity)
  have hid : (2 / 3 + 2 * x) * x ^ 2 * (x - x ^ 3 / 6) ^ 2 -
      (x ^ 3 / 3 + a * x ^ 5) * (2 * x - 2 * x ^ 3 / 3 + a * x ^ 5) =
      x ^ 4 * ((2 / 3 + 2 * x) * (1 - x ^ 2 / 6) ^ 2 -
        (1 / 3 + a * x ^ 2) * (2 - 2 * x ^ 2 / 3 + a * x ^ 4)) := by
    ring
  have hfin : (2 / 3 + 2 * x) * x ^ 2 * (x - x ^ 3 / 6) ^ 2 ≤
      (2 / 3 + 2 * x) * x ^ 2 * sin x ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have key : sin x ^ 2 - x ^ 2 * cos x ^ 2 ≤ (2 / 3 + 2 * x) * (x ^ 2 * sin x ^ 2) := by
    nlinarith [mul_nonneg (pow_pos h0 4).le hD]
  have hB : trigGap x = (sin x ^ 2 - x ^ 2 * cos x ^ 2) / (x ^ 2 * sin x ^ 2) := by
    unfold trigGap
    field_simp
  rw [hB, div_le_iff₀ (by positivity)]
  exact key

/-- **`B < 2/3`** (`radial-cap.html#trig`). For `0 < z < π`,
`B(z) = 1/z² - cot² z < 2/3`. Proof: `B` is strictly decreasing on `(0, π)` and
`B(ε) ≤ 2/3 + 2ε` near `0`, so `B ≤ 2/3`, and then `B(z) < B(z/2) ≤ 2/3`. -/
theorem trigGap_lt_two_thirds (z : ℝ) (h0 : 0 < z) (h1 : z < Real.pi) : trigGap z < 2 / 3 := by
  have hle : ∀ w, 0 < w → w < π → trigGap w ≤ 2 / 3 := by
    intro w hw0 hw1
    have lim : Tendsto (fun ε : ℝ => 2 / 3 + 2 * ε) (𝓝[>] 0) (𝓝 (2 / 3)) :=
      ((by fun_prop : Continuous fun ε : ℝ => 2 / 3 + 2 * ε).tendsto' 0 (2 / 3)
        (by norm_num)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min w 1 from lt_min hw0 one_pos)]
      with ε hε
    have hεw : ε < w := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_right _ _)).le
    exact (strictAntiOn_trigGap ⟨hε.1, by linarith⟩ ⟨hw0, hw1⟩ hεw).le.trans
      (trigGap_le_near_zero hε.1 hε1)
  calc trigGap z < trigGap (z / 2) :=
        strictAntiOn_trigGap ⟨half_pos h0, by linarith⟩ ⟨h0, h1⟩ (half_lt_self h0)
    _ ≤ 2 / 3 := hle _ (half_pos h0) (by linarith)

/-- `B(1/2) > 3/5`, from the Taylor bounds `cos (1/2) ≤ 7/8 + 5/1536` and
`sin (1/2) ≥ 1/2 - 1/48 - 1/3200`. -/
theorem three_fifths_lt_trigGap_half : 3 / 5 < trigGap (1 / 2) := by
  obtain ⟨hsL, -, -, hcU⟩ := sin_cos_bounds (x := 1 / 2) (by norm_num) (by norm_num)
  have hpi := pi_gt_three
  have hs : 0 < sin (1 / 2) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hc : 0 < cos (1 / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 := pow_le_pow_left₀ hc.le hcU 2
  have hs2 := pow_le_pow_left₀ (by norm_num) hsL 2
  have h : cos (1 / 2) ^ 2 / sin (1 / 2) ^ 2 < 17 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    norm_num at hc2 hs2 ⊢
    linarith
  have e : (1 : ℝ) / (1 / 2) ^ 2 = 4 := by norm_num
  unfold trigGap
  rw [e, div_pow]
  linarith

/-- **Short rays** (`radial-cap.html#all`). For `0 < z ≤ 1/2`, `B(z) > 3/5`; hence
`1 - α - B(z) < 0` at depth `α = 2/5`. Proof: `B` is decreasing and `B(1/2) > 3/5`. -/
theorem three_fifths_lt_trigGap (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1 / 2) :
    3 / 5 < trigGap z := by
  have hpi := pi_gt_three
  exact three_fifths_lt_trigGap_half.trans_le
    (strictAntiOn_trigGap.antitoneOn ⟨h0, by linarith⟩ ⟨by norm_num, by linarith⟩ h1)

/-! ### Radial identities -/

/-- **Riccati equation** (`radial-cap.html#all`). If `j > 0` at `r`, `j' = dj` and
`dj' = -K j` at `r`, then `h = dj / j` has `h'(r) = -K - h(r)²`. -/
theorem hasDerivAt_logDeriv (j dj : ℝ → ℝ) (K r : ℝ) (hj : 0 < j r)
    (h1 : HasDerivAt j (dj r) r) (h2 : HasDerivAt dj (-K * j r) r) :
    HasDerivAt (fun t => dj t / j t) (-K - (dj r / j r) ^ 2) r := by
  convert h2.fun_div h1 hj.ne' using 1
  field_simp

/-- **First derivative of `F = -(1/2) log (j / r)`** (`radial-cap.html#all`). If `r > 0`,
`j(r) > 0` and `j' = dj` at `r`, then `F'(r) = -(h(r) - 1/r)/2` with `h = dj / j`. -/
theorem hasDerivAt_neg_half_log_ratio (j dj : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hj : 0 < j r)
    (h1 : HasDerivAt j (dj r) r) :
    HasDerivAt (fun t => -(1 / 2) * Real.log (j t / t)) (-(dj r / j r - 1 / r) / 2) r := by
  have hq : j r / r ≠ 0 := (div_pos hj hr).ne'
  convert ((h1.fun_div (hasDerivAt_id' r) hr.ne').log hq).const_mul (-(1 / 2)) using 1
  field_simp

/-- **Second derivative of `F`** (`radial-cap.html#all`). With `j'' = -K j` at `r`, the
function `F' = -(h - 1/t)/2` has derivative `(K + h² - 1/r²)/2` at `r`, where `h = dj / j`.
Together with `hasDerivAt_neg_half_log_ratio` this is `2 F'' = K + h² - 1/r²`. -/
theorem hasDerivAt_neg_half_log_ratio_deriv (j dj : ℝ → ℝ) (K r : ℝ) (hr : 0 < r)
    (hj : 0 < j r) (h1 : HasDerivAt j (dj r) r) (h2 : HasDerivAt dj (-K * j r) r) :
    HasDerivAt (fun t => -(dj t / j t - 1 / t) / 2)
      ((K + (dj r / j r) ^ 2 - 1 / r ^ 2) / 2) r := by
  have hinv := (hasDerivAt_const r (1 : ℝ)).fun_div (hasDerivAt_id' r) hr.ne'
  convert (((hasDerivAt_logDeriv j dj K r hj h1 h2).fun_sub hinv).fun_neg).div_const 2 using 1
  field_simp
  ring

/-! ### The scalar Wronskian comparison -/

/-- **Comparison identity** (`radial-cap.html#compare`). Let `j₁, j₂` solve
`jᵢ'' = -kᵢ jᵢ` on `[0, r]` (first derivative `djᵢ`, `kᵢ` continuous on `[0, r]`) with
`jᵢ(0) = 0` and `jᵢ(r) ≠ 0`. Then the log-derivatives `hᵢ = djᵢ / jᵢ` satisfy
`h₁(r) - h₂(r) = (∫₀ʳ (k₂ - k₁) j₁ j₂) / (j₁(r) j₂(r))`. Proof: the Wronskian
`w = dj₁ j₂ - j₁ dj₂` has `w' = (k₂ - k₁) j₁ j₂` and `w(0) = 0`. -/
theorem logDeriv_sub_eq_integral (j₁ j₂ dj₁ dj₂ k₁ k₂ : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hk₁ : ContinuousOn k₁ (Set.Icc 0 r)) (hk₂ : ContinuousOn k₂ (Set.Icc 0 r))
    (h₁ : ∀ t ∈ Set.Icc 0 r, HasDerivAt j₁ (dj₁ t) t)
    (h₂ : ∀ t ∈ Set.Icc 0 r, HasDerivAt j₂ (dj₂ t) t)
    (hd₁ : ∀ t ∈ Set.Icc 0 r, HasDerivAt dj₁ (-k₁ t * j₁ t) t)
    (hd₂ : ∀ t ∈ Set.Icc 0 r, HasDerivAt dj₂ (-k₂ t * j₂ t) t)
    (hj₁0 : j₁ 0 = 0) (hj₂0 : j₂ 0 = 0) (hj₁r : j₁ r ≠ 0) (hj₂r : j₂ r ≠ 0) :
    dj₁ r / j₁ r - dj₂ r / j₂ r =
      (∫ v in (0 : ℝ)..r, (k₂ v - k₁ v) * j₁ v * j₂ v) / (j₁ r * j₂ r) := by
  have hI : Set.uIcc 0 r = Set.Icc 0 r := Set.uIcc_of_le hr.le
  have hderiv : ∀ x ∈ Set.uIcc 0 r, HasDerivAt (fun t => dj₁ t * j₂ t - j₁ t * dj₂ t)
      ((k₂ x - k₁ x) * j₁ x * j₂ x) x := by
    intro x hx
    rw [hI] at hx
    convert ((hd₁ x hx).fun_mul (h₂ x hx)).fun_sub ((h₁ x hx).fun_mul (hd₂ x hx)) using 1
    ring
  have hc₁ : ContinuousOn j₁ (Set.Icc 0 r) :=
    fun t ht => (h₁ t ht).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn j₂ (Set.Icc 0 r) :=
    fun t ht => (h₂ t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun v => (k₂ v - k₁ v) * j₁ v * j₂ v)
      MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact ((hk₂.sub hk₁).mul hc₁).mul hc₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => dj₁ t * j₂ t - j₁ t * dj₂ t) hderiv hint, hj₁0, hj₂0]
  field_simp
  ring

/-! ### The uniform estimate and the numerics of the case split -/

/-- **Uniform estimate** (`radial-cap.html#trig`). Let `M > 0`, `r > 0` with `√M r < π/2`,
and suppose the radial log-derivative `h` dominates the model value `√M cot(√M r)` (the
value for constant curvature `M`, which is positive because `√M r < π/2`). Then for every
real `K`, `K + h² - 1/r² ≥ K - M B(√M r)`. The hypothesis `h ≥ √M cot(√M r) > 0` gives
`h² ≥ M cot²(√M r)`, and `M / (√M r)² = 1/r²`. -/
theorem sub_mul_trigGap_le (M r K h : ℝ) (hM : 0 < M) (hr : 0 < r)
    (hz : Real.sqrt M * r < Real.pi / 2)
    (hh : Real.sqrt M * (Real.cos (Real.sqrt M * r) / Real.sin (Real.sqrt M * r)) ≤ h) :
    K - M * trigGap (Real.sqrt M * r) ≤ K + h ^ 2 - 1 / r ^ 2 := by
  have hpi := pi_pos
  have hz0 : 0 < Real.sqrt M * r := mul_pos (Real.sqrt_pos.mpr hM) hr
  have hc : 0 < cos (Real.sqrt M * r) / sin (Real.sqrt M * r) :=
    div_pos (cos_pos_of_mem_Ioo ⟨by linarith, hz⟩)
      (sin_pos_of_pos_of_lt_pi hz0 (by linarith))
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow, sq_sqrt hM.le] at hsq
  have hz2 : (Real.sqrt M * r) ^ 2 = M * r ^ 2 := by rw [mul_pow, sq_sqrt hM.le]
  have e : M * (1 / (M * r ^ 2)) = 1 / r ^ 2 := by field_simp
  unfold trigGap
  rw [hz2, mul_sub, e]
  linarith

/-- **Long rays** (`radial-cap.html#all`): `√(11/10) · 4/3 < π/2`, so for curvature at most
`11/10` a ray of length `4/3` stays inside the range `√M r < π/2` of the uniform estimate. -/
theorem sqrt_mul_four_thirds_lt : Real.sqrt (11 / 10) * (4 / 3) < Real.pi / 2 := by
  have hpi := pi_gt_three
  have h : Real.sqrt (11 / 10) < 9 / 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

end RicciFlow.Analysis.RadialCapTrigBound
