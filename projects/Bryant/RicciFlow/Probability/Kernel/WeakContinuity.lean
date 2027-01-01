/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Markov kernels from weakly continuous probability rows

The open-set implication of Portmanteau and the measurable pi-system theorem
turn an actual weakly continuous family of probability measures into a Markov
kernel with exactly those rows. No Borel-space instance on the space of
probability measures, density representation or measurable diagonal patch is
assumed. A metrizable Borel target has the required closed-set approximation.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [HasOuterApproxClosed Y]

namespace MeasureTheory.ProbabilityMeasure

/-- Weak continuity of actual probability rows implies measurability of their
underlying measures for the Giry measurable structure. The target measurable
space is its Borel space; the source only needs measurable open sets. -/
theorem measurable_toMeasure_of_continuous
    (mu : X → ProbabilityMeasure Y) (hmu : Continuous mu) :
    Measurable (fun x => (mu x : Measure Y)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set Y | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmu.continuousAt hU

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory.Kernel

/-- The actual Markov kernel whose rows are a given weakly continuous family
of probability measures. -/
def ofContinuousProbability (mu : X → ProbabilityMeasure Y) (hmu : Continuous mu) :
    Kernel X Y where
  toFun x := mu x
  measurable' := ProbabilityMeasure.measurable_toMeasure_of_continuous mu hmu

instance ofContinuousProbability.instIsMarkovKernel
    (mu : X → ProbabilityMeasure Y) (hmu : Continuous mu) :
    IsMarkovKernel (ofContinuousProbability mu hmu) :=
  ⟨fun x => (mu x).prop⟩

@[simp] theorem ofContinuousProbability_apply
    (mu : X → ProbabilityMeasure Y) (hmu : Continuous mu) (x : X) :
    ofContinuousProbability mu hmu x = (mu x : Measure Y) := rfl

end ProbabilityTheory.Kernel
