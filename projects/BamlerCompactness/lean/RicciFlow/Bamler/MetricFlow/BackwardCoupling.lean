/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.MeasureTheory.Measure.CouplingMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
/-! # Canonical cross-time coupling of conjugate heat probabilities
The coordinate order is earlier slice, later slice. This is the actual measure
used in journal Proposition 4.5 and Lemma 4.6, constructed from the backward kernel.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The canonical coupling of an earlier and later conjugate probability,
with earlier coordinate first. -/
noncomputable def ConjugateHeatFlow.backwardCoupling
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) :
    Measure (F.Slice s × F.Slice t) :=
  ((μ.probability t : Measure (F.Slice t)).compProd (F.kernel s t hst)).map Prod.swap

/-- The canonical cross-time measure has the two required actual marginals. -/
theorem ConjugateHeatFlow.backwardCoupling_isCoupling
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) :
    (μ.backwardCoupling F s t hst).IsCoupling
      (μ.probability s : Measure (F.Slice s)) (μ.probability t : Measure (F.Slice t)) := by
  have h : ((μ.probability t : Measure (F.Slice t)).compProd (F.kernel s t hst)).IsCoupling
      (μ.probability t : Measure (F.Slice t)) (μ.probability s : Measure (F.Slice s)) :=
    ⟨Measure.fst_compProd _ _, by rw [Measure.snd_compProd, μ.reproduction s t hst]⟩
  exact h.swap

/-- The canonical cross-time coupling is a probability measure. -/
instance ConjugateHeatFlow.backwardCoupling_isProbabilityMeasure
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) :
    IsProbabilityMeasure (μ.backwardCoupling F s t hst) :=
  (μ.backwardCoupling_isCoupling F s t hst).isProbabilityMeasure

/-- Tonelli formula for the canonical coupling, valid with infinite nonnegative costs. -/
theorem ConjugateHeatFlow.lintegral_backwardCoupling
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (f : F.Slice s × F.Slice t → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂μ.backwardCoupling F s t hst) =
      ∫⁻ y, ∫⁻ x, f (x, y) ∂F.kernel s t hst y
        ∂(μ.probability t : Measure (F.Slice t)) := by
  rw [backwardCoupling, lintegral_map hf measurable_swap]
  exact Measure.lintegral_compProd (f := fun p => f p.swap) (hf.comp measurable_swap)

/-- Fubini formula for the canonical coupling when the cost is integrable. -/
theorem ConjugateHeatFlow.integral_backwardCoupling
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : F.Slice s × F.Slice t → E) (hf : Integrable f (μ.backwardCoupling F s t hst)) :
    (∫ p, f p ∂μ.backwardCoupling F s t hst) =
      ∫ y, ∫ x, f (x, y) ∂F.kernel s t hst y
        ∂(μ.probability t : Measure (F.Slice t)) := by
  rw [backwardCoupling, integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
  apply Measure.integral_compProd
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable).mp hf
end Bamler.MetricFlow
