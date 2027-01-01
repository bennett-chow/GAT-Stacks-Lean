/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! # A common concentration time-error budget -/
open Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal
/-- One positive time accuracy makes both concentration square-root errors
smaller than any prescribed positive real budget, including H=0. -/
theorem ENNReal.exists_two_sqrt_time_budget (H : NNReal) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 ≤ d → d < δ →
      ENNReal.ofReal ((H : ℝ) * d) ^ (1 / (2 : ℝ)) +
        ENNReal.ofReal ((H : ℝ) * d) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal η := by
  have hc : ContinuousAt (fun d : ℝ => 2 * Real.sqrt ((H : ℝ) * d)) 0 := by fun_prop
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨δ,hδ,?_⟩
  intro d hd hδd
  have hh := hsmall (show dist d 0 < δ by simpa [Real.dist_eq,abs_of_nonneg hd] using hδd)
  have hbound : Real.sqrt ((H : ℝ) * d) + Real.sqrt ((H : ℝ) * d) ≤ η := by
    have hs : |2 * Real.sqrt ((H : ℝ) * d)| < η := by simpa [Real.dist_eq] using hh
    have hu := (le_abs_self _).trans_lt hs
    linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg H.coe_nonneg hd) (by norm_num),
    ← Real.sqrt_eq_rpow,← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbound
