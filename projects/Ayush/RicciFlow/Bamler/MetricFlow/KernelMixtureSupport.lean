/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Support
/-! # The common support of arbitrary nonzero future kernel mixtures -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Evolving any nonzero terminal measure through a strictly positive time separation
gives the intrinsic support. No finite mass or moment assumption is needed. -/
theorem kernel_comp_support_of_ne_zero {I : Set ℝ} (F : MetricFlow.{u} I)
    (s T : I) (hsT : s < T) (μ : Measure (F.Slice T)) [NeZero μ] :
    (F.kernel s T hsT.le ∘ₘ μ).support = F.sliceSupport s := by
  obtain ⟨x, _⟩ := (Filter.Eventually.of_forall
    (fun _ : F.Slice T => True.intro) : ∀ᵐ _ ∂μ, True).exists
  rw [F.sliceSupport_eq_kernel_support s T hsT x]
  apply Subset.antisymm
  · exact (Measure.absolutelyContinuous_comp_of_forall_rows μ _
      (fun y => F.kernel_absolutelyContinuous s T hsT y x)).support_mono
  · exact (Measure.absolutelyContinuous_comp_of_forall_dominating_rows μ _
      (fun y => F.kernel_absolutelyContinuous s T hsT x y)).support_mono
end Bamler.MetricFlow
