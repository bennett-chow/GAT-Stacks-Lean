/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
/-! # The canonical terminal support point
At a greatest time, the terminal heat-kernel probability is a Dirac measure.
Its actual support inclusion sends every terminal support point to that pole.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
universe u
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {F : MetricFlow.{u} I} {T : ℝ}
/-- Every terminal support point maps to the original heat-kernel pole. -/
theorem ofConjugateHeatFlowSupport_terminal_val
    (hT : IsGreatest I T) (x : F.Slice ⟨T, hT.1⟩)
    (y : (ofConjugateHeatFlowSupport
      (F.conjugateHeatKernelOfGreatest hT x)).flow.Slice ⟨T, hT.1⟩) : y.val = x := by
  have hsub : ((F.conjugateHeatKernelOfGreatest hT x).probability ⟨T, hT.1⟩ :
      Measure (F.Slice ⟨T, hT.1⟩)).support ⊆ {x} := by
    rw [F.conjugateHeatKernelOfGreatest_probability_self]
    exact Measure.support_subset_of_isClosed isClosed_singleton
      ((mem_ae_dirac_iff (measurableSet_singleton x)).mpr rfl)
  exact hsub y.property
end Bamler.MetricFlowPair
