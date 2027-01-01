/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Kernel.WeakContinuity
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.MeasureComp
/-! # Support of weakly continuous Markov rows inside their mixtures -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace ProbabilityTheory.Kernel
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [HasOuterApproxClosed Y]
/-- At every support point of the mixing measure, the support of a weakly continuous
Markov row is contained in the support of the actual mixture. The mixing measure
need not be finite; no full-support or source measurability-of-opens assumption is used. -/
theorem support_row_subset_support_comp_of_continuous
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (hκ : Continuous (fun x => (κ x).toProbabilityMeasure))
    (μ : Measure X) {x : X} (hx : x ∈ μ.support) :
    (κ x).support ⊆ (κ ∘ₘ μ).support := by
  intro y hy
  rw [Measure.support_eq_forall_isOpen]
  intro U hyU hU
  have hpos : 0 < κ x U :=
    (Measure.mem_support_iff_forall y).mp hy U (hU.mem_nhds hyU)
  have hl : LowerSemicontinuous (fun z => κ z U) := by
    rw [lowerSemicontinuous_iff_le_liminf]
    intro z
    exact le_liminf_measure_open_of_tendsto (hκ.continuousAt) hU
  have ho : IsOpen {z | 0 < κ z U} := hl.isOpen_preimage 0
  have hm : 0 < μ {z | 0 < κ z U} :=
    (Measure.mem_support_iff_forall x).mp hx _ (ho.mem_nhds hpos)
  rw [Measure.bind_apply hU.measurableSet κ.aemeasurable]
  apply (lintegral_pos_iff_support (κ.measurable_coe hU.measurableSet)).mpr
  simpa only [Function.support, ne_eq, ← pos_iff_ne_zero] using hm
end ProbabilityTheory.Kernel
