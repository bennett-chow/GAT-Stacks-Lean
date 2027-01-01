/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.ChartDistortion
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # A dimensional chart error for every prescribed isoperimetric defect -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry

/-- The chart error is chosen before all geometry. The exact distortion tends
to one as the error tends to zero; any positive requested defect absorbs it. -/
theorem exists_isoperimetric_chart_error (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 + η) ^ (n * (n - 1)) *
        ENNReal.ofReal (1 / (1 - η)) ^ (n * (n - 1)) ≤ 1 := by
  let k := n * (n - 1)
  let f : ℝ → ℝ := fun η => (1 - δ) * (1 + η) ^ k * (1 / (1 - η)) ^ k
  have hc : ContinuousAt f 0 := by
    dsimp [f]
    fun_prop (disch := norm_num)
  have hf0 : f 0 < 1 := by simpa [f] using sub_lt_self (1 : ℝ) hδ
  have hev : ∀ᶠ η in 𝓝 0, f η < 1 := hc.eventually (gt_mem_nhds hf0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let η := min (r / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηr : η < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hnear : dist η 0 < r := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hη] using hηr
  have hf : f η ≤ 1 := (hball hnear).le
  refine ⟨η, hη, hη1, ?_⟩
  have hh := ENNReal.ofReal_le_ofReal hf
  dsimp [f] at hh
  rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)),
    ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - δ),
    ENNReal.ofReal_pow (by linarith : 0 ≤ 1 + η),
    ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / (1 - η)), ENNReal.ofReal_one] at hh
  exact hh

end RicciFlow.Geometry.Comparison.Isoperimetry
