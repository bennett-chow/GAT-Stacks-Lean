/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sine test functions for second-variation estimates

Elementary facts about the test function `t ↦ sin(π t / 2ℓ)` used in index-form (second
variation of length) estimates:

- `Real.deriv_sin_const_mul`: `(sin(c t))' = c cos(c t)`;
- `Real.integral_deriv_sin_sq`: the energy `∫₀^ℓ ((sin(π t / 2ℓ))')² dt = π² / 8ℓ`;
- `Real.abs_sin_sq_sub_sin_sq_le`: `|sin² x - sin² y| ≤ 2 |x - y|`;
- `Real.exists_split_sin_bound`: for a continuous `R` on `[0, d]` and `m ≥ 0`, the sum of the
  index-form bounds on the two tails `[a, d]` and `[0, d - a]` with the test function
  `sin(π t / 2(d - a))` is at most `m π² / 2 - 2 d ∫₀^d R + ε` for some `a ∈ (0, d/2]`.

These lemmas were moved from `RicciFlow.Geometry.DistanceSecondVariation`, where they are used
for Bamler's `H_n`-concentration barrier, to this general home. Their short names are unchanged.
-/

open Set
open scoped Interval

namespace Real

/-- The derivative of the test function `sin(c t)`. -/
theorem deriv_sin_const_mul (c t : ℝ) :
    deriv (fun t => Real.sin (c * t)) t = c * Real.cos (c * t) := by
  have h := (Real.hasDerivAt_sin (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  simp only [Function.comp_def, mul_one] at h
  rw [h.deriv, mul_comm]

/-- The energy of the test function: `∫₀^ℓ ((sin(c t))')² dt = π² / (8ℓ)` for `c = π / (2ℓ)`. -/
theorem integral_deriv_sin_sq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ t in (0 : ℝ)..ℓ, deriv (fun t => Real.sin (π / (2 * ℓ) * t)) t ^ 2 = π ^ 2 / (8 * ℓ) := by
  set c : ℝ := π / (2 * ℓ) with hcdef
  have hc : c ≠ 0 := by positivity
  have hcℓ : c * ℓ = π / 2 := by rw [hcdef]; field_simp
  simp_rw [deriv_sin_const_mul, mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hc, integral_cos_sq,
    mul_zero, hcℓ, Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero, smul_eq_mul, hcdef]
  field_simp
  ring

/-- `|sin² x - sin² y| ≤ 2 |x - y|`. -/
theorem abs_sin_sq_sub_sin_sq_le (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ 2 * |x - y| := by
  have h1 : Real.sin x ^ 2 - Real.sin y ^ 2 =
      (Real.sin x - Real.sin y) * (Real.sin x + Real.sin y) := by
    ring
  rw [h1, abs_mul]
  have h2 : |Real.sin x + Real.sin y| ≤ 2 := by
    have := abs_add_le (Real.sin x) (Real.sin y)
    linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y]
  calc |Real.sin x - Real.sin y| * |Real.sin x + Real.sin y| ≤ |x - y| * 2 :=
        mul_le_mul (Real.abs_sin_sub_sin_le x y) h2 (abs_nonneg _) (abs_nonneg _)
    _ = 2 * |x - y| := mul_comm _ _

/-- **The split sine test functions.** For a continuous `R` (the Ricci curvature along a
geodesic of length `d`) and `m ≥ 0` (`m = n - 1`), the sum of the index-form bounds on the two
tails `[a, d]` and `[0, d - a]` with the test function `sin(π t / 2(d - a))` approaches
`m π² / 2 - 2 d ∫₀^d R` as `a → 0`: for every `ε > 0` some `a ∈ (0, d/2]` gives an error
at most `ε`. The Ricci weights `sin²` and `cos²` on the overlap sum to `1` up to `O(a)`. -/
theorem exists_split_sin_bound {R : ℝ → ℝ} (hR : Continuous R) {d m : ℝ} (hd : 0 < d)
    (hm : 0 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ d / 2 ∧
      2 * d * ((∫ t in (0 : ℝ)..(d - a),
          (m * deriv (fun t => Real.sin (π / (2 * (d - a)) * t)) t ^ 2 -
            Real.sin (π / (2 * (d - a)) * t) ^ 2 * R (a + t))) +
        ∫ t in (0 : ℝ)..(d - a),
          (m * deriv (fun t => Real.sin (π / (2 * (d - a)) * t)) t ^ 2 -
            Real.sin (π / (2 * (d - a)) * t) ^ 2 * R (d - (a + t)))) ≤
      m * π ^ 2 / 2 - 2 * d * (∫ s in (0 : ℝ)..d, R s) + ε := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d)).exists_bound_of_continuousOn
    hR.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hd.le⟩)
  have hCabs : ∀ s ∈ Icc (0 : ℝ) d, |R s| ≤ C := fun s hs => by
    simpa only [Real.norm_eq_abs] using hC s hs
  set K : ℝ := 2 * m * π ^ 2 / d + 2 * d * C * (2 + π) + 1 with hKdef
  have hK : 0 < K := by positivity
  set a : ℝ := min (d / 2) (ε / K) with hadef
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have had : a ≤ d / 2 := min_le_left _ _
  have haK : a * K ≤ ε := by
    have := min_le_right (d / 2) (ε / K)
    rw [← hadef] at this
    calc a * K ≤ ε / K * K := mul_le_mul_of_nonneg_right this hK.le
      _ = ε := div_mul_cancel₀ ε hK.ne'
  refine ⟨a, ha, had, ?_⟩
  set ℓ : ℝ := d - a with hℓdef
  have hℓd : d / 2 ≤ ℓ := by rw [hℓdef]; linarith
  have hℓ : 0 < ℓ := by linarith
  have haℓ : a ≤ ℓ := by linarith
  set c : ℝ := π / (2 * ℓ) with hcdef
  have hcpos : 0 < c := by positivity
  have hcℓ : c * ℓ = π / 2 := by rw [hcdef]; field_simp
  have hdφ : deriv (fun t => Real.sin (c * t)) = fun t => c * Real.cos (c * t) :=
    funext (deriv_sin_const_mul c)
  have hG := integral_deriv_sin_sq hℓ
  rw [← hcdef] at hG
  -- continuity and integrability
  have hcont_d : Continuous fun t => m * deriv (fun t => Real.sin (c * t)) t ^ 2 := by
    rw [hdφ]
    fun_prop
  have hiY : ∀ u v : ℝ, IntervalIntegrable (fun t => Real.sin (c * t) ^ 2 * R (a + t))
      MeasureTheory.volume u v := fun u v =>
    (by fun_prop : Continuous fun t => Real.sin (c * t) ^ 2 * R (a + t)).intervalIntegrable u v
  have hiX : ∀ u v : ℝ, IntervalIntegrable (fun t => Real.sin (c * t) ^ 2 * R (d - (a + t)))
      MeasureTheory.volume u v := fun u v =>
    (by fun_prop : Continuous fun t => Real.sin (c * t) ^ 2 * R (d - (a + t))).intervalIntegrable
      u v
  rw [intervalIntegral.integral_sub (hcont_d.intervalIntegrable _ _) (hiY _ _),
    intervalIntegral.integral_sub (hcont_d.intervalIntegrable _ _) (hiX _ _),
    intervalIntegral.integral_const_mul, hG]
  -- change variables in the two Ricci integrals
  set A : ℝ → ℝ := fun s => Real.sin (c * (s - a)) ^ 2 with hAdef
  set B : ℝ → ℝ := fun s => Real.cos (c * s) ^ 2 with hBdef
  have hY : (∫ t in (0 : ℝ)..ℓ, Real.sin (c * t) ^ 2 * R (a + t)) =
      ∫ s in a..d, A s * R s := by
    have h := intervalIntegral.integral_comp_add_left (fun s => A s * R s) a
      (a := (0 : ℝ)) (b := ℓ)
    simp only [hAdef, add_sub_cancel_left, add_zero] at h
    rw [h, hℓdef, add_sub_cancel]
  have hX : (∫ t in (0 : ℝ)..ℓ, Real.sin (c * t) ^ 2 * R (d - (a + t))) =
      ∫ s in (0 : ℝ)..ℓ, B s * R s := by
    have h := intervalIntegral.integral_comp_sub_left (fun s => B s * R s) ℓ
      (a := (0 : ℝ)) (b := ℓ)
    simp only [hBdef, sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : c * (ℓ - t) = π / 2 - c * t := by rw [mul_sub, hcℓ]
    rw [h1, Real.cos_pi_div_two_sub]
    congr 2
    rw [hℓdef]
    ring
  rw [hY, hX]
  -- the defect `D`
  have hiR : ∀ u v : ℝ, IntervalIntegrable R MeasureTheory.volume u v :=
    fun u v => hR.intervalIntegrable u v
  have hiA : ∀ u v : ℝ, IntervalIntegrable (fun s => A s * R s) MeasureTheory.volume u v :=
    fun u v => (by fun_prop : Continuous fun s => A s * R s).intervalIntegrable u v
  have hiB : ∀ u v : ℝ, IntervalIntegrable (fun s => B s * R s) MeasureTheory.volume u v :=
    fun u v => (by fun_prop : Continuous fun s => B s * R s).intervalIntegrable u v
  set D : ℝ := (∫ s in (0 : ℝ)..d, R s) - (∫ s in a..d, A s * R s) -
    ∫ s in (0 : ℝ)..ℓ, B s * R s with hDdef
  have hDsplit : D = (∫ s in (0 : ℝ)..a, (R s - B s * R s)) +
      (∫ s in a..ℓ, (R s - A s * R s - B s * R s)) + ∫ s in ℓ..d, (R s - A s * R s) := by
    rw [intervalIntegral.integral_sub (hiR _ _) (hiB _ _),
      intervalIntegral.integral_sub ((hiR _ _).sub (hiA _ _)) (hiB _ _),
      intervalIntegral.integral_sub (hiR _ _) (hiA _ _),
      intervalIntegral.integral_sub (hiR _ _) (hiA _ _), hDdef,
      ← intervalIntegral.integral_add_adjacent_intervals (hiR 0 a) (hiR a d),
      ← intervalIntegral.integral_add_adjacent_intervals (hiR a ℓ) (hiR ℓ d),
      ← intervalIntegral.integral_add_adjacent_intervals (hiA a ℓ) (hiA ℓ d),
      ← intervalIntegral.integral_add_adjacent_intervals (hiB 0 a) (hiB a ℓ)]
    ring
  have hmemI : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ d → ∀ s ∈ Ι u v, s ∈ Icc (0 : ℝ) d := by
    intro u v hu huv hv s hs
    rw [Set.uIoc_of_le huv] at hs
    exact ⟨hu.trans hs.1.le, hs.2.trans hv⟩
  have hB01 : ∀ s, 0 ≤ B s ∧ B s ≤ 1 := fun s =>
    ⟨sq_nonneg _, by rw [hBdef]; simpa using Real.cos_sq_le_one (c * s)⟩
  have hA01 : ∀ s, 0 ≤ A s ∧ A s ≤ 1 := fun s =>
    ⟨sq_nonneg _, by rw [hAdef]; simpa using Real.sin_sq_le_one (c * (s - a))⟩
  have hD1 : ‖∫ s in (0 : ℝ)..a, (R s - B s * R s)‖ ≤ C * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hsI := hmemI le_rfl ha.le (by linarith) s hs
    rw [Real.norm_eq_abs, show R s - B s * R s = (1 - B s) * R s by ring, abs_mul]
    have h1 : |1 - B s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hB01 s]
    calc |1 - B s| * |R s| ≤ 1 * C := mul_le_mul h1 (hCabs s hsI) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hD3 : ‖∫ s in ℓ..d, (R s - A s * R s)‖ ≤ C * |d - ℓ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hsI := hmemI hℓ.le (by linarith) le_rfl s hs
    rw [Real.norm_eq_abs, show R s - A s * R s = (1 - A s) * R s by ring, abs_mul]
    have h1 : |1 - A s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hA01 s]
    calc |1 - A s| * |R s| ≤ 1 * C := mul_le_mul h1 (hCabs s hsI) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hD2 : ‖∫ s in a..ℓ, (R s - A s * R s - B s * R s)‖ ≤ (π * a / ℓ * C) * |ℓ - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hsI := hmemI ha.le haℓ (by linarith) s hs
    rw [Real.norm_eq_abs, show R s - A s * R s - B s * R s = (1 - A s - B s) * R s by ring,
      abs_mul]
    have h1 : |1 - A s - B s| ≤ π * a / ℓ := by
      have e : 1 - A s - B s = Real.sin (c * s) ^ 2 - Real.sin (c * (s - a)) ^ 2 := by
        rw [hAdef, hBdef]
        simp only
        linarith [Real.sin_sq_add_cos_sq (c * s)]
      rw [e]
      refine (abs_sin_sq_sub_sin_sq_le _ _).trans (le_of_eq ?_)
      rw [show c * s - c * (s - a) = c * a by ring, abs_of_pos (mul_pos hcpos ha), hcdef]
      field_simp
    exact mul_le_mul h1 (hCabs s hsI) (abs_nonneg _) (by positivity)
  have hDbound : D ≤ (2 + π) * C * a := by
    have habs : |D| ≤ C * a + (π * a / ℓ * C) * (ℓ - a) + C * a := by
      rw [hDsplit]
      have e1 : |a - 0| = a := by rw [sub_zero, abs_of_pos ha]
      have e2 : |ℓ - a| = ℓ - a := abs_of_nonneg (by linarith)
      have e3 : |d - ℓ| = a := by rw [hℓdef, sub_sub_cancel, abs_of_pos ha]
      rw [e1] at hD1
      rw [e2] at hD2
      rw [e3] at hD3
      rw [← Real.norm_eq_abs]
      exact (norm_add₃_le).trans (add_le_add_three hD1 hD2 hD3)
    have hmid : (π * a / ℓ * C) * (ℓ - a) ≤ π * a * C := by
      have h1 : (π * a / ℓ * C) * (ℓ - a) = π * a * C * ((ℓ - a) / ℓ) := by
        field_simp
      rw [h1]
      have h2 : (ℓ - a) / ℓ ≤ 1 := by rw [div_le_one hℓ]; linarith
      have h3 : 0 ≤ π * a * C := by positivity
      nlinarith
    linarith [le_abs_self D]
  -- the energy term
  have hE : m * (π ^ 2 / (8 * ℓ)) * 4 * d ≤ m * π ^ 2 / 2 + 2 * m * π ^ 2 / d * a := by
    have h1 : m * (π ^ 2 / (8 * ℓ)) * 4 * d = m * π ^ 2 / 2 * (d / ℓ) := by
      field_simp
      ring
    have h2 : d / ℓ ≤ 1 + 2 * a / d := by
      rw [div_le_iff₀ hℓ]
      have : d = ℓ + a := by rw [hℓdef]; ring
      have h3 : 2 * a / d * ℓ ≥ a := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hd]
        nlinarith
      nlinarith
    have h4 : 0 ≤ m * π ^ 2 / 2 := by positivity
    calc m * (π ^ 2 / (8 * ℓ)) * 4 * d = m * π ^ 2 / 2 * (d / ℓ) := h1
      _ ≤ m * π ^ 2 / 2 * (1 + 2 * a / d) := mul_le_mul_of_nonneg_left h2 h4
      _ = m * π ^ 2 / 2 + m * π ^ 2 / d * a := by ring
      _ ≤ m * π ^ 2 / 2 + 2 * m * π ^ 2 / d * a := by
        have h5 : 0 ≤ m * π ^ 2 / d * a := by positivity
        rw [show 2 * m * π ^ 2 / d * a = 2 * (m * π ^ 2 / d * a) by ring]
        linarith
  have hfinal : 2 * m * π ^ 2 / d * a + 2 * d * ((2 + π) * C * a) ≤ ε := by
    have : a * K = 2 * m * π ^ 2 / d * a + 2 * d * ((2 + π) * C * a) + a := by
      rw [hKdef]
      ring
    linarith
  have hDd : 2 * d * D ≤ 2 * d * ((2 + π) * C * a) :=
    mul_le_mul_of_nonneg_left hDbound (by positivity)
  rw [hDdef] at hDd
  linarith

end Real
