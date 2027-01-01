/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-! Selecting an actual time slice from a continuous energy integral. The
rescaling factor is tracked explicitly across the interval [t,2t]. -/

noncomputable section
open Set MeasureTheory

namespace RicciFlow.Analysis

/-- The averaged time-weighted energy controls a genuine time slice, and
rescaling by 4s costs at most 16 on [t,2t]. -/
theorem exists_weighted_energy_slice {D : ℝ → ℝ} {t η : ℝ} (ht : 0 < t)
    (hD : ContinuousOn D (Icc t (2 * t)))
    (hD0 : ∀ s ∈ Icc t (2 * t), 0 ≤ D s)
    (hbudget : (∫ s in t..2 * t, 2 * s * D s) ≤ η) :
    ∃ s ∈ Icc t (2 * t), 2 * t * s * D s ≤ η ∧ 16 * s ^ 2 * D s ≤ 16 * η := by
  let F := fun s => 2 * s * D s
  have hF : ContinuousOn F (Icc t (2 * t)) :=
    (continuousOn_const.mul continuousOn_id).mul hD
  have hle : t ≤ 2 * t := by linarith
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, le_rfl, hle⟩ hF
  have hi : IntervalIntegrable F volume t (2 * t) := by
    apply hF.intervalIntegrable_of_Icc hle
  have hmean := intervalIntegral.integral_mono_on hle
    (f := fun _ => F s) intervalIntegrable_const hi (fun z hz => hmin hz)
  rw [intervalIntegral.integral_const] at hmean
  have hsmall : 2 * t * s * D s ≤ η := by
    have hh := hmean.trans hbudget
    change (2 * t - t) * (2 * s * D s) ≤ η at hh
    nlinarith only [hh]
  refine ⟨s, hs, hsmall, ?_⟩
  have hnonneg : 0 ≤ s * D s := mul_nonneg (ht.le.trans hs.1) (hD0 s hs)
  have hscale := mul_le_mul_of_nonneg_right hs.2 hnonneg
  nlinarith only [hscale, hsmall]

end RicciFlow.Analysis
