/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceBallInTerminalWindow
import RicciFlow.Bamler.MetricFlow.ParabolicBall

/-! # A terminal parabolic ball from the first distance moment on the pole's own slice -/
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Contraction of the two actual backward kernels bounds their transport cost at the
base of the parabolic ball by a single distance moment at the moving point's time. -/
theorem closed_mem_terminal_parabolicBall_of_first_moment
    {I : Set ℝ} (F : MetricFlow.{u} I) (z y : F.SpaceTime) (le : y.time ≤ z.time)
    (R : ℝ≥0) (base : (z.time : ℝ) - (R ^ 2 : ℝ≥0) ∈ I)
    (early : (z.time : ℝ) - (R ^ 2 : ℝ≥0) ≤ y.time)
    (cost : (∫⁻ x, edist y.point x ∂F.kernel y.time z.time le z.point) < (R : ℝ≥0∞)) :
    y ∈ F.parabolicBall z R base := by
  refine ⟨early,(show (y.time : ℝ) ≤ z.time from le).trans
    (le_add_of_nonneg_right (NNReal.coe_nonneg (R ^ 2))),?_⟩
  have contract := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
    ⟨_,base⟩ y.time z.time y.time early le le_rfl z.point y.point
  apply contract.trans_lt
  rw [F.kernelProbability_self,wassersteinOnePrimal_comm,wassersteinOnePrimal_dirac]
  exact cost

end RicciFlow.VolumeDichotomy
