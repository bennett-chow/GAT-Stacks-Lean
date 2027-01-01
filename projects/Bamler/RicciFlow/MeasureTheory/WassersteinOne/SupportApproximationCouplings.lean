/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.OptimalEmbeddedCoupling
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
/-! # Actual optimal approximation couplings to a limiting support -/
universe u v w q a
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- Actual couplings of varying original sources with the support of a fixed
limit attain the ambient transport cost and therefore have vanishing cost. -/
theorem exists_couplings_onSupport_of_tendsto_wassersteinOnePrimal
    {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]
    {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ρ : ProbabilityMeasure Z)
    (i : ∀ n, X n → Z) (hi : ∀ n, MeasurableEmbedding (i n))
    (hlim : Tendsto (fun n => wassersteinOnePrimal ((μ n).map (i n)) ρ) atTop (𝓝 0)) :
    ∃ q : ∀ n, Measure (X n × (ρ : Measure Z).support),
      (∀ n, (q n).IsCoupling (μ n) ρ.onSupport) ∧
      (∀ n, (∫⁻ z, edist (i n z.1) z.2.val ∂q n) =
        wassersteinOnePrimal ((μ n).map (i n)) ρ) ∧
      Tendsto (fun n => ∫⁻ z, edist (i n z.1) z.2.val ∂q n) atTop (𝓝 0) := by
  have hex (n : ℕ) := exists_isCoupling_lintegral_embedded_edist_eq (μ n) ρ.onSupport
    (i n) Subtype.val (hi n)
    (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet)
  choose q hq hc using hex
  have he (n : ℕ) : (∫⁻ z, edist (i n z.1) z.2.val ∂q n) =
      wassersteinOnePrimal ((μ n).map (i n)) ρ := by
    simpa only [ρ.onSupport_map_subtype] using hc n
  exact ⟨q, hq, he, hlim.congr (fun n => (he n).symm)⟩
end MeasureTheory.ProbabilityMeasure
