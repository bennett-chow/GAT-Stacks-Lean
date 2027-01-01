/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinP.Separability

/-!
# The metric space `P^p(X)` of probability measures of finite `p`-th moment

The journal's prose after Proposition 2.3 (p. 1129): the probability measures of finite `p`-th
moment form a complete metric space `P^p(X)`, independent of the base point, and Lemma 2.4 makes
it separable. Here `P^p(X)` is the set `WassersteinP.finiteMomentSet p X` of points of the
extended `p`-transport space at finite distance from every point mass. Finiteness from one
point mass is enough (`WassersteinP.mem_finiteMomentSet_iff`).

`WassersteinP.FiniteMoment p X` bundles this set. For a real exponent `1 ≤ p` it is a metric
space with the `p`-transport distance (`WassersteinP.FiniteMoment.edist_eq`). Over a complete
separable metric space it is complete, because the set is closed in the complete extended space,
and separable by journal Lemma 2.4.
-/

open MeasureTheory ProbabilityMeasure TopologicalSpace Set
open scoped ENNReal

namespace MeasureTheory.WassersteinP

variable (p : ℝ) (X : Type*) [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Fact (1 ≤ p)]

/-- The journal's `P^p(X)` as a subset of the extended `p`-transport space: the probability
measures at finite `p`-transport distance from every point mass. -/
def finiteMomentSet : Set (WassersteinP p X) :=
  {μ | ∀ x : X, edist μ (ofProbabilityMeasure (Measure.dirac x).toProbabilityMeasure) ≠ ∞}

/-- The journal's `P^p(X)`: probability measures of finite `p`-th moment, with the
`p`-transport distance. -/
def FiniteMoment : Type _ := ↥(finiteMomentSet p X)

variable {p X}

/-- Finite distance from one point mass gives finite distance from every point mass. -/
theorem mem_finiteMomentSet_iff (x₀ : X) (μ : WassersteinP p X) :
    μ ∈ finiteMomentSet p X ↔
      edist μ (ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure) ≠ ∞ :=
  ⟨fun h => h x₀, fun h x =>
    (wassersteinPrimal_dirac_ne_top_iff Fact.out μ.toProbabilityMeasure x₀ x).1 h⟩

/-- `P^p(X)` is the set of points at finite distance from any one point mass. -/
theorem finiteMomentSet_eq (x₀ : X) :
    finiteMomentSet p X =
      {μ : WassersteinP p X |
        edist μ (ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure) ≠ ∞} :=
  Set.ext fun μ => mem_finiteMomentSet_iff x₀ μ

/-- `P^p(X)` is closed in the extended `p`-transport space. -/
theorem isClosed_finiteMomentSet : IsClosed (finiteMomentSet p X) := by
  have h : finiteMomentSet p X =
      ⋂ x : X, Metric.eball (ofProbabilityMeasure (Measure.dirac x).toProbabilityMeasure) ∞ := by
    ext μ
    simp [finiteMomentSet, Metric.mem_eball, lt_top_iff_ne_top]
  rw [h]
  exact isClosed_iInter fun _ => Metric.isClosed_eball_top

/-- Two probability measures of finite `p`-th moment are at finite `p`-transport distance. -/
theorem edist_ne_top_of_mem_finiteMomentSet {μ ν : WassersteinP p X}
    (hμ : μ ∈ finiteMomentSet p X) (hν : ν ∈ finiteMomentSet p X) : edist μ ν ≠ ∞ := by
  obtain ⟨x₀⟩ := μ.toProbabilityMeasure.nonempty
  set δ := ofProbabilityMeasure (p := p) (Measure.dirac x₀).toProbabilityMeasure
  refine ne_top_of_le_ne_top ?_ (edist_triangle μ δ ν)
  rw [edist_comm δ ν]
  exact ENNReal.add_ne_top.2 ⟨hμ x₀, hν x₀⟩

namespace FiniteMoment

/-- A probability measure of finite `p`-th moment as a point of the extended `p`-transport
space. -/
def toWassersteinP (μ : FiniteMoment p X) : WassersteinP p X := Subtype.val μ

/-- Points of `P^p(X)` lie in `finiteMomentSet`. -/
theorem toWassersteinP_mem (μ : FiniteMoment p X) : μ.toWassersteinP ∈ finiteMomentSet p X :=
  Subtype.property μ

/-- Points of `P^p(X)` are determined by their underlying probability measure. -/
@[ext] theorem ext {μ ν : FiniteMoment p X} (h : μ.toWassersteinP = ν.toWassersteinP) :
    μ = ν :=
  Subtype.ext h

/-- **`P^p(X)` is a metric space** with the `p`-transport distance, for a real `1 ≤ p`. -/
noncomputable instance instMetricSpace : MetricSpace (FiniteMoment p X) :=
  @EMetricSpace.toMetricSpace _ (inferInstanceAs (EMetricSpace (finiteMomentSet p X)))
    fun μ ν => edist_ne_top_of_mem_finiteMomentSet (Subtype.property μ) (Subtype.property ν)

/-- The distance on `P^p(X)` is the `p`-transport distance. -/
theorem edist_eq (μ ν : FiniteMoment p X) :
    edist μ ν = wassersteinPrimal p μ.toWassersteinP.toProbabilityMeasure
      ν.toWassersteinP.toProbabilityMeasure := rfl

/-- The distance on `P^p(X)` is the real `p`-transport distance. -/
theorem dist_eq (μ ν : FiniteMoment p X) :
    dist μ ν = (wassersteinPrimal p μ.toWassersteinP.toProbabilityMeasure
      ν.toWassersteinP.toProbabilityMeasure).toReal := rfl

/-- The inclusion of `P^p(X)` into the extended `p`-transport space is an isometry. -/
theorem isometry_toWassersteinP :
    Isometry (toWassersteinP : FiniteMoment p X → WassersteinP p X) := fun _ _ => rfl

/-- **`P^p(X)` is complete** over a complete separable metric space, for a real `1 ≤ p`. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (FiniteMoment p X) :=
  isClosed_finiteMomentSet.completeSpace_coe

/-- **`P^p(X)` is separable** over a complete separable metric space, for a real `1 ≤ p`:
journal Lemma 2.4. -/
instance instSeparableSpace [CompleteSpace X] [SeparableSpace X] :
    SeparableSpace (FiniteMoment p X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : IsEmpty (FiniteMoment p X) :=
      ⟨fun μ => hX.false (Classical.choice μ.toWassersteinP.toProbabilityMeasure.nonempty)⟩
    infer_instance
  · have h := isSeparable_setOf_edist_dirac_ne_top (p := p) x₀
    rw [← finiteMomentSet_eq] at h
    exact h.separableSpace

end FiniteMoment

end MeasureTheory.WassersteinP
