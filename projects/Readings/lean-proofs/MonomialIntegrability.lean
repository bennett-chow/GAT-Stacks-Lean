/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integrability of monomial weights on the unit disk

Let `D = {z ∈ ℂ : |z| < 1}` be the unit disk with Lebesgue measure `dλ` (area measure).
For a real exponent `γ`, the weight `|z|^{2γ}` is integrable on `D` exactly when `γ > -1`,
and then `∫_D |z|^{2γ} dλ = π / (γ + 1)`.
The computation is in polar coordinates: `dλ = r dr dθ`, so
`∫_D |z|^{2γ} dλ = 2π ∫₀¹ r^{2γ+1} dr = 2π / (2γ + 2) = π / (γ + 1)`,
and `r^{2γ+1}` is integrable near `0` exactly when `2γ + 1 > -1`.
The constant is `2 · area(D) = 2π` times the radial integral, as in Mathlib's
`integral_fun_norm_addHaar` with `dim_ℝ ℂ = 2` and `area(D) = π`.

Mixed term. In the divisor step of the analytic minimal model program
(`foundations/kahler-ricci-flow/analytic-minimal-model-program/lean-klt-divisor-step.html`),
one integrates `J (f/J)^p = f^p J^{1-p}` with `p > 1`, where in a chart
`f = |z|^{2a}` and `J = |z|^{2b}`. Since `f^p J^{1-p} = |z|^{2(p a - (p - 1) b)}` for `z ≠ 0`,
the mixed term is integrable on `D` exactly when `p a - (p - 1) b > -1`.
At `p = 1` this is the klt condition `a > -1` on the discrepancy `a`.
Since the condition is open in `p`, it persists for `p` slightly above `1`.
These are one-variable statements; a polydisk version needs Fubini and is not proved here.
-/

namespace RicciFlow.Kahler

open MeasureTheory Metric Set Real

/-- The weight `|z|^{2γ}` is integrable on the open unit disk of `ℂ` (Lebesgue measure)
exactly when `γ > -1`. In polar coordinates this is integrability of `r^{2γ+1}` on `(0, 1)`. -/
theorem integrableOn_norm_rpow_unitDisk_iff (γ : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ (2 * γ)) (ball (0 : ℂ) 1) ↔ -1 < γ := by
  refine (integrableOn_fun_norm_addHaar (E := ℂ) volume (f := fun r : ℝ => r ^ (2 * γ))
    (r := 1)).trans ?_
  rw [Complex.finrank_real_complex,
    integrableOn_congr_fun (g := fun y : ℝ => y ^ (2 * γ + 1)) ?_ measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  · constructor <;> intro h <;> linarith
  · intro y hy
    simp only [smul_eq_mul]
    rw [Real.rpow_add hy.1, Real.rpow_one]
    norm_num
    ring

/-- For `γ > -1`, `∫_D |z|^{2γ} dλ = π / (γ + 1)` on the open unit disk `D` of `ℂ`.
Polar coordinates give `2 · area(D) · ∫₀¹ r^{2γ+1} dr = 2π / (2γ + 2)`; the hypothesis
`γ > -1` makes the radial integral finite (`Real.zero_rpow` needs `2γ + 2 ≠ 0`). -/
theorem integral_norm_rpow_unitDisk {γ : ℝ} (hγ : -1 < γ) :
    ∫ z in ball (0 : ℂ) 1, ‖z‖ ^ (2 * γ) = π / (γ + 1) := by
  have h1 : ∫ z in ball (0 : ℂ) 1, ‖z‖ ^ (2 * γ) =
      ∫ z : ℂ, (Iio (1 : ℝ)).indicator (fun r : ℝ => r ^ (2 * γ)) ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext z
    simp [indicator]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Iio (1 : ℝ)).indicator (fun r : ℝ => r ^ (2 * γ)) y = 1 / (2 * γ + 2) := by
    rw [Complex.finrank_real_complex]
    calc _ = ∫ y in Ioo (0 : ℝ) 1, y ^ (2 * γ + 1) := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          congr 1
          ext y
          by_cases h0 : 0 < y <;> by_cases h1 : y < 1 <;>
            simp [indicator, h0, h1, Real.rpow_add, Real.rpow_one]
          ring
      _ = ∫ y in (0 : ℝ)..1, y ^ (2 * γ + 1) := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = 1 / (2 * γ + 2) := by
          rw [integral_rpow (Or.inl (by linarith)),
            Real.zero_rpow (by linarith : (2 * γ + 1 + 1) ≠ 0)]
          norm_num
          ring
  have h3 : (volume : Measure ℂ).real (ball 0 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [h1, integral_fun_norm_addHaar, h2, h3, Complex.finrank_real_complex]
  have : γ + 1 ≠ 0 := by linarith
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- The mixed term `f^p J^{1-p}`, with `f = |z|^{2a}` and `J = |z|^{2b}`, is integrable on the
unit disk exactly when `p a - (p - 1) b > -1`. Off `z = 0` it equals `|z|^{2(p a - (p - 1) b)}`,
and `{0}` is a null set, so this reduces to `integrableOn_norm_rpow_unitDisk_iff`. -/
theorem integrableOn_mixed_unitDisk_iff (p a b : ℝ) :
    IntegrableOn (fun z : ℂ => (‖z‖ ^ (2 * a)) ^ p * (‖z‖ ^ (2 * b)) ^ (1 - p))
      (ball (0 : ℂ) 1) ↔ -1 < p * a - (p - 1) * b := by
  rw [← integrableOn_norm_rpow_unitDisk_iff]
  refine integrable_congr (ae_restrict_of_ae ?_)
  have h0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))
  filter_upwards [h0] with z hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [← Real.rpow_mul hz'.le, ← Real.rpow_mul hz'.le, ← Real.rpow_add hz']
  ring_nf

end RicciFlow.Kahler
