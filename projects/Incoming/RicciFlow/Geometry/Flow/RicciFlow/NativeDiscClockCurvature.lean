/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSpeed

/-! # Lower scalar curvature from physical speed order -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The density speed differentiates to minus twice
the physical scalar curvature. Use the antitone speed
on the entire positive time interval before restarting. -/
def nativeDiscClockCurvatureContract : Prop :=
  ∀ (T d : ℝ) (v R : ℝ → ℝ), 0 ≤ d →
    AntitoneOn (fun t => v t - d * Real.log t) (Ioo 0 T) →
    (∀ t ∈ Ioo 0 T, HasDerivAt v (-2 * R t) t) →
    ∀ t ∈ Ioo 0 T, -(d / (2 * t)) ≤ R t ∧
      ∀ s ∈ Ioc 0 t, -(d / (2 * s)) ≤ R t

/-- First differentiate on the open interval. The lower
bound at the restart follows from ordering the denominators. -/
theorem native_disc_clock_curvature : nativeDiscClockCurvatureContract := by
  intro T d v R hd ha hv t ht
  have hn := ha.derivWithin_nonpos (x := t)
  have hder := (hv t ht).sub ((Real.hasDerivAt_log ht.1.ne').const_mul d)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] at hn
  have hu : -2 * R t - d * t⁻¹ ≤ 0 := hder.deriv ▸ hn
  have hl : -(d / (2 * t)) ≤ R t := by
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv d]
    linarith only [hu]
  refine ⟨hl, fun s hs => le_trans (neg_le_neg ?_) hl⟩
  exact div_le_div_of_nonneg_left hd (mul_pos zero_lt_two hs.1)
    (mul_le_mul_of_nonneg_left hs.2 zero_le_two)

end DifferentialGeometry.PDE.RicciFlow
end
