/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskMeanValue
import RicciFlow.Analysis.Elliptic.AffineDiskForm

/-! # From eigenvalues to circle averages, including ramified disks -/

open MeasureTheory Set
open scoped ContDiff

namespace Complex

variable {X : Type*} {n : ℕ} {l b : ℝ} {g : X → Fin n → ℝ}
  {S : Set X} {f r : ℂ → ℝ}

/-- In a unitary eigenbasis the squared components of the disk velocity
are nonnegative. The velocity can vanish. No frame is differentiated. -/
theorem eigenvalue_mean (hl : 0 < l) (hg : ∀ x ∈ S, ∀ i, g x i ∈ Icc l b)
    (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r)
    (axis : ∀ z : ℂ, ‖z‖ < 1 → ∃ x ∈ S, ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧
      diskLevi r z ≤ ∑ i, t i ∧ diskLevi f z = ∑ i, g x i * t i)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    l * ((∫ i : Circle, r i ∂ν) - r 0) ≤ (∫ i : Circle, f i ∂ν) - f 0 := by
  have h : ContDiff ℝ ∞ (fun z => -l * r z) := contDiff_const.mul hr
  have sign (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ diskLevi (fun y => f y + -l * r y) z := by
    obtain ⟨x, hx, t, ht, ref, eq⟩ := axis z hz
    have ge : l * ∑ i, t i ≤ ∑ i, g x i * t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg x hx i).1 (ht i)
    rw [diskLevi_add hf h, diskLevi_const_mul, eq]
    linarith [mul_le_mul_of_nonneg_left ref hl.le]
  have smooth (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u) : Integrable (fun i : Circle => u i) ν := by
    have hcont : Continuous (fun i : Circle => u i) := hu.continuous.comp continuous_subtype_val
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sub := submean_of_diskLevi_nonneg (hf.add h) sign ν
  rw [integral_add (smooth _ hf) (smooth _ h), integral_const_mul] at sub
  linarith

end Complex
