/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # Continuous backward kernels on strict future slabs -/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Backward kernels as points of the actual extended Wasserstein space. -/
noncomputable def pastKernelTransport (F : MetricFlow.{u} I) (s : I)
    (x : {x : F.SpaceTime // s < x.time}) : WassersteinOne (F.Slice s) :=
  WassersteinOne.ofProbabilityMeasure
    (F.kernelProbability s x.val.time x.property.le x.val.point)

/-- The backward-kernel map is continuous for primal transport on the strict future. -/
theorem continuous_pastKernelTransport (F : MetricFlow.{u} I) (s : I) :
    Continuous (F.pastKernelTransport s) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [EMetric.continuousAt_iff']
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hmem : x.val ∈ F.pastKernelBall s
      (F.kernelProbability s x.val.time x.property.le x.val.point) r := by
    refine ⟨x.property, ?_⟩
    rwa [wassersteinOnePrimal_self]
  have ho := (F.isOpen_pastKernelBall s
    (F.kernelProbability s x.val.time x.property.le x.val.point) r).preimage
      (continuous_subtype_val (p := fun y : F.SpaceTime => s < y.time))
  filter_upwards [ho.mem_nhds hmem] with y hy
  obtain ⟨_, hc⟩ := hy
  change wassersteinOnePrimal
    (F.kernelProbability s y.val.time y.property.le y.val.point)
    (F.kernelProbability s x.val.time x.property.le x.val.point) < ε
  exact (by rwa [wassersteinOnePrimal_comm] : _ < (r : ℝ≥0∞)).trans hrε

/-- The backward-kernel map is also weakly continuous on the strict future. -/
theorem continuous_pastKernelProbability (F : MetricFlow.{u} I) (s : I) :
    Continuous (fun x : {x : F.SpaceTime // s < x.time} =>
      F.kernelProbability s x.val.time x.property.le x.val.point) :=
  WassersteinOne.continuous_toProbabilityMeasure.comp (F.continuous_pastKernelTransport s)

end Bamler.MetricFlow
