/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling
import RicciFlow.MeasureTheory.Measure.CouplingPullback
/-! # Actual optimal couplings of embedded source probabilities -/
open MeasureTheory Set
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
universe u v w

/-- Construct an actual coupling of the ORIGINAL source probabilities attaining
the ambient transport cost of their images under measurable embeddings into
a complete second countable metric space. Infinite costs are allowed; the
source carriers need only be measurable, and the embeddings need not be isometric. -/
theorem exists_isCoupling_lintegral_embedded_edist_eq
    {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (f : X → Z) (g : Y → Z) (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) :
    ∃ q : Measure (X × Y), q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      (∫⁻ p, edist (f p.1) (g p.2) ∂q) = wassersteinOnePrimal (μ.map f) (ν.map g) := by
  obtain ⟨Q, hQ, hcost⟩ := exists_isCoupling_lintegral_edist_eq (μ.map f) (ν.map g)
  obtain ⟨q, hq, hmap⟩ := exists_isCoupling_pullback μ ν hf hg hQ
  refine ⟨q, hq, ?_⟩
  exact (lintegral_map measurable_edist (hf.measurable.prodMap hg.measurable)).symm.trans
    ((congrArg (fun m => ∫⁻ p, edist p.1 p.2 ∂m) hmap).trans hcost)
end MeasureTheory.ProbabilityMeasure
