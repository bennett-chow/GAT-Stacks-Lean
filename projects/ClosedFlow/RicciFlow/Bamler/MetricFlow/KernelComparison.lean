/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Transport

/-! # Comparing backward kernels from different terminal times -/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Restrict a terminal point's backward kernels to the past of any earlier cutoff. -/
noncomputable def conjugateHeatKernelOnPast (F : MetricFlow.{u} I)
    (r t : I) (hrt : r ≤ t) (x : F.Slice t) :
    (F.restrict (show I ∩ Iic (r : ℝ) ⊆ I from inter_subset_left)).ConjugateHeatFlow where
  probability s := F.kernelProbability ⟨s,s.property.1⟩ t (s.property.2.trans hrt) x
  reproduction s u hsu := by
    change F.kernel ⟨s,s.property.1⟩ t (s.property.2.trans hrt) x =
      F.kernel ⟨s,s.property.1⟩ ⟨u,u.property.1⟩ hsu ∘ₘ
        F.kernel ⟨u,u.property.1⟩ t (u.property.2.trans hrt) x
    exact congrArg (fun κ => κ x)
      (F.kernel_comp ⟨s,s.property.1⟩ ⟨u,u.property.1⟩ t hsu (u.property.2.trans hrt)).symm

/-- Backward transport comparison is monotone even when the two terminal times differ. -/
theorem wassersteinOnePrimal_kernel_mono_of_terminal_times (F : MetricFlow.{u} I)
    (s r t u : I) (hsr : s ≤ r) (hrt : r ≤ t) (hru : r ≤ u)
    (x : F.Slice t) (y : F.Slice u) :
    wassersteinOnePrimal (F.kernelProbability s t (hsr.trans hrt) x)
      (F.kernelProbability s u (hsr.trans hru) y) ≤
    wassersteinOnePrimal (F.kernelProbability r t hrt x)
      (F.kernelProbability r u hru y) := by
  exact ConjugateHeatFlow.wassersteinOnePrimal_le
    (F.restrict (show I ∩ Iic (r : ℝ) ⊆ I from inter_subset_left))
    (conjugateHeatKernelOnPast F r t hrt x) (conjugateHeatKernelOnPast F r u hru y)
    ⟨s,s.property,hsr⟩ ⟨r,r.property,show (r : ℝ) ≤ r from le_rfl⟩ hsr
end Bamler.MetricFlow
