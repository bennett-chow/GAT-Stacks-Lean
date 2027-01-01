/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CircleConverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Weak and harmonic circle estimates from the strict case -/

open MeasureTheory
open scoped ContDiff

namespace Complex

variable {f : ℂ → ℝ}

/-- It suffices to know the weak sign inside the disk. -/
theorem submean_of_diskLevi_nonneg (hf : ContDiff ℝ ∞ f)
    (pos : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ diskLevi f z)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    f 0 ≤ ∫ i : Circle, f i ∂ν := by
  by_contra! gap
  let δ := (f 0 - ∫ i : Circle, f i ∂ν) / 2
  have hd : 0 < δ := by unfold δ; linarith
  let Q := fun z : ℂ => δ * ‖z‖ ^ 2
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)
  have strict (z : ℂ) (hz : ‖z‖ < 1) : 0 < diskLevi (fun y => f y + Q y) z := by
    rw [diskLevi_add hf hQ]
    unfold Q
    rw [diskLevi_norm_sq]
    exact add_pos_of_nonneg_of_pos (pos z hz) hd
  have h := submean_of_diskLevi_pos (f := fun y => f y + Q y) (hf.add hQ) strict ν
  have cf : Continuous (fun i : Circle => f i) := hf.continuous.comp continuous_subtype_val
  have fi : Integrable (fun i : Circle => f i) ν :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (fun i : Circle => f i + Q i) = fun i : Circle => f i + δ := by
    ext i
    simp [Q]
  rw [eq, integral_add fi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  have zero : Q 0 = 0 := by simp [Q]
  rw [zero, add_zero] at h
  unfold δ at h
  linarith

/-- Apply the weak inequality to both signs to recover equality. -/
theorem mean_of_diskLevi_zero (hf : ContDiff ℝ ∞ f)
    (zero : ∀ z : ℂ, ‖z‖ < 1 → diskLevi f z = 0)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    (∫ i : Circle, f i ∂ν) = f 0 := by
  have neg (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ diskLevi (fun y => -f y) z := by
    rw [diskLevi_neg hf, zero z hz, neg_zero]
  have h := submean_of_diskLevi_nonneg (f := fun y => -f y) hf.neg neg ν
  rw [integral_neg] at h
  exact le_antisymm (neg_le_neg_iff.mp h)
    (submean_of_diskLevi_nonneg hf (fun z hz => (zero z hz).ge) ν)

end Complex
