/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exact physical rescaling of the weighted kernel potential -/
noncomputable section
namespace RicciFlow.VolumeDichotomy.Closing

/-- The normalized potential rescales exactly after multiplication by the
actual kernel, including its zero set and an arbitrary fixed floor shift. -/
theorem regularNash_weighted_entropy_rescaling
    (n : ℕ) {r : ℝ} (hr : 0 < r) (K C : ℝ) :
    (-Real.log (r ^ n * K) - (n : ℝ) / 2 * Real.log (4 * Real.pi) + C) * (r ^ n * K) =
      r ^ n * ((-Real.log K - (n : ℝ) / 2 * Real.log (4 * Real.pi * r ^ 2) + C) * K) := by
  by_cases hK : K = 0
  · simp only [hK,mul_zero]
  · rw [Real.log_mul (pow_ne_zero n hr.ne') hK,Real.log_pow,
      Real.log_mul (by positivity : 4 * Real.pi ≠ 0) (pow_ne_zero 2 hr.ne'),Real.log_pow]
    norm_num
    ring

end RicciFlow.VolumeDichotomy.Closing
