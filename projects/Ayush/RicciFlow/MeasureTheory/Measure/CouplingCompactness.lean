/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness of couplings

Tightness of both marginal families gives tightness of the joint measures.
Fixed marginals define a closed set in the weak topology. On complete separable
metric spaces the set of all couplings of two probabilities is compact.
-/

open Set
open scoped Topology

namespace MeasureTheory

/-- Joint measures with marginals in two tight families form a tight family. -/
theorem isTightMeasureSet_of_isCoupling
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {S : Set (Measure (X × Y))} {A : Set (Measure X)} {B : Set (Measure Y)}
    (hA : IsTightMeasureSet A) (hB : IsTightMeasureSet B)
    (hS : ∀ q ∈ S, ∃ μ ∈ A, ∃ ν ∈ B, q.IsCoupling μ ν) :
    IsTightMeasureSet S := by
  apply IsTightMeasureSet.prodMk
  · apply hA.subset
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨μ, hμ, ν, _, hcouple⟩ := hS q hq
    simpa only [hcouple.fst_eq] using hμ
  · apply hB.subset
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨μ, _, ν, hν, hcouple⟩ := hS q hq
    simpa only [hcouple.snd_eq] using hν

namespace ProbabilityMeasure

/-- The set of couplings of two fixed probabilities is weakly closed. -/
theorem isClosed_setOf_isCoupling
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    IsClosed {q : ProbabilityMeasure (X × Y) |
      (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)} := by
  have heq : {q : ProbabilityMeasure (X × Y) |
      (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)} =
      {q | q.map Prod.fst = μ} ∩ {q | q.map Prod.snd = ν} := by
    ext q
    change Measure.IsCoupling _ _ _ ↔ _ ∧ _
    constructor
    · intro h
      exact ⟨Subtype.ext h.fst_eq, Subtype.ext h.snd_eq⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  rw [heq]
  exact (isClosed_eq (continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (continuous_map continuous_snd) continuous_const)


/-- Couplings of fixed probabilities on complete separable metric spaces form
a compact set for weak convergence. -/
theorem isCompact_setOf_isCoupling
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [CompleteSpace X] [CompleteSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    IsCompact {q : ProbabilityMeasure (X × Y) |
      (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)} := by
  let S := {q : ProbabilityMeasure (X × Y) |
      (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)}
  have ht : IsTightMeasureSet {((q : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | q ∈ S} := by
    apply isTightMeasureSet_of_isCoupling
      (A := {(μ : Measure X)}) (B := {(ν : Measure Y)})
      isTightMeasureSet_singleton isTightMeasureSet_singleton
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨μ, rfl, ν, rfl, hq⟩
  have hc := isCompact_closure_of_isTightMeasureSet ht
  rwa [(isClosed_setOf_isCoupling μ ν).closure_eq] at hc

end ProbabilityMeasure
end MeasureTheory
