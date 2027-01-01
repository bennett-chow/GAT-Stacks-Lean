/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Choosing a time slice from a weighted energy integral -/

set_option autoImplicit false
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

/-- An integrated backward-time energy gives a slice with controlled
quadratically weighted energy. No sign assumption on the upper bound is needed. -/
theorem exists_time_sq_mul_le_of_integral_time_mul_le
    {a b T C : ℝ} {G : ℝ → ℝ} (hab : a < b) (hbT : b < T)
    (hG : ContinuousOn G (Icc a b)) (hGpos : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hbound : (∫ t in a..b, (T - t) * G t) ≤ C) :
    ∃ t ∈ Icc a b, (T - t) ^ 2 * G t ≤ (T - a) * C / (b - a) := by
  let F := fun t => (T - t) * G t
  have hF : ContinuousOn F (Icc a b) := (continuousOn_const.sub continuousOn_id).mul hG
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hF
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (show IntervalIntegrable (fun _ : ℝ => F t) volume a b from intervalIntegrable_const)
    (hF.intervalIntegrable_of_Icc hab.le) (fun r hr => hmin hr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hmean : F t ≤ C / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by nlinarith only [hi, hbound])
  have hFt : 0 ≤ F t := mul_nonneg (sub_nonneg.mpr (ht.2.trans hbT.le)) (hGpos t ht)
  refine ⟨t, ht, ?_⟩
  calc
    (T - t) ^ 2 * G t = (T - t) * F t := by dsimp only [F]; ring
    _ ≤ (T - a) * F t := mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 T) hFt
    _ ≤ (T - a) * (C / (b - a)) :=
      mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr (hab.le.trans hbT.le))
    _ = _ := by ring

end RicciFlow.Analysis.Calculus
