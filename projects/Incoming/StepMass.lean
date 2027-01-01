/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # Two-sided bounds at one interior time -/

open MeasureTheory Real
open scoped ENNReal

namespace MMPCheck

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- A single ordinary step of length b/2 from zero has density exp(w/b).
Only boundedness of this one output is needed here. -/
theorem interior_step_bounds {b C : ℝ} {P : Set (G → ℝ)} {m : (G → ℝ) → Measure G}
    {w : G → ℝ} (hb : 0 < b) (h : SolvesExponentialStep P m μ (b / 2) 0 w)
    (bound : ∀ x, |w x| ≤ C) :
    μ.withDensity (fun _ => ENNReal.ofReal (exp (-C / b))) ≤ m w ∧
      m w ≤ μ.withDensity (fun _ => ENNReal.ofReal (exp (C / b))) := by
  rw [h.2, exponentialStep, show 2 * (b / 2) = b by ring]
  constructor
  · apply withDensity_mono
    exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by simpa using (abs_le.mp (bound x)).1) hb.le))
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by simpa using (abs_le.mp (bound x)).2) hb.le))

/-- Scaling a comparison of measures with an arbitrary nonnegative factor. -/
theorem scale_mass_comparison {α β : Measure G} (h : α ≤ β) (c : ℝ) :
    ENNReal.ofReal c • α ≤ ENNReal.ofReal c • β := by
  intro S
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h S) bot_le

/-- The lower coefficient is independent of the new time s. -/
theorem lower_mass_factor {b s c : ℝ} {α : Measure G} (hb : 0 < b) (hs : 0 < s)
    (n : ℕ) (h : μ.withDensity (fun _ => ENNReal.ofReal c) ≤ α) :
    μ.withDensity (fun _ => ENNReal.ofReal (c / b ^ n * s ^ n)) ≤
      ENNReal.ofReal ((s / b) ^ n) • α := by
  have e : c / b ^ n * s ^ n = (s / b) ^ n * c := by rw [div_pow]; ring
  rw [e, ENNReal.ofReal_mul (by positivity), withDensity_const, mul_smul]
  rw [withDensity_const] at h
  exact scale_mass_comparison h _

/-- Doubling the background adds 2n log 2 to the upper speed bound. -/
theorem upper_mass_factor (n : ℕ) {a : ℝ} {α : Measure G}
    (h : α ≤ μ.withDensity (fun _ => ENNReal.ofReal (exp a))) :
    ENNReal.ofReal ((2 : ℝ) ^ n) • α ≤
      μ.withDensity (fun _ => ENNReal.ofReal (exp ((2 * (n * log 2 + a)) / 2))) := by
  have e : 2 * ((n : ℝ) * log 2 + a) / 2 = n * log 2 + a := by ring
  rw [e, exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_mul (by positivity), withDensity_const, mul_smul]
  rw [withDensity_const] at h
  exact scale_mass_comparison h _

end MMPCheck
