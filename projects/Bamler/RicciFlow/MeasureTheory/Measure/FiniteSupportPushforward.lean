/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support

/-!
# Pushforward from a finite subspace

Singleton masses are preserved by inclusion, and the pushforward's support
is contained in the finite subspace. These bridge intrinsic finite probabilities
and ambient finite-support probabilities.
-/

open Set

namespace MeasureTheory.ProbabilityMeasure
/-- Inclusion of a measurable subspace preserves the mass of each singleton. -/
theorem map_subtype_apply_singleton
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Set X) (ν : ProbabilityMeasure S) (x : S) :
    (ν.map (fun y : S => (y : X)) : Measure X) {(x : X)} = (ν : Measure S) {x} := by
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe
    (measurableSet_singleton _)]
  congr 1
  ext y
  simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
/-- The inclusion pushforward of a finite probability has support within the
finite subspace. -/
theorem support_map_finset_subtype_subset
    {X : Type*} [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (S : Finset X) (ν : ProbabilityMeasure S) :
    (ν.map (fun y : S => (y : X)) : Measure X).support ⊆ (S : Set X) := by
  apply Measure.support_subset_of_isClosed S.finite_toSet.isClosed
  change (ν.map (fun y : S => (y : X)) : Measure X) (S : Set X)ᶜ = 0
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe
    S.finite_toSet.isClosed.measurableSet.compl]
  have he : (fun y : S => (y : X)) ⁻¹' (S : Set X)ᶜ = ∅ := by
    ext y
    simp
  rw [he, measure_empty]
end MeasureTheory.ProbabilityMeasure
