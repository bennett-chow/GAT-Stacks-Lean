/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Alignment
import RicciFlow.MeasureTheory.Measure.CouplingLimitIsometry
/-! # One ambient-limit isometry before all tested probabilities -/
open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology
universe u
namespace MeasureTheory.ProbabilityMeasure
/-- One isometry, chosen from full-support reference probabilities, identifies every
pair whose cost vanishes in the same common ambients. Tested probabilities need no moments. -/
theorem exists_isometryEquiv_forall_map_eq_of_cost_tendsto_zero
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ₀ : ProbabilityMeasure X) (ν₀ : ProbabilityMeasure Y)
    [(μ₀ : Measure X).IsOpenPosMeasure] [(ν₀ : Measure Y).IsOpenPosMeasure]
    (e : ℕ → Metric.CommonEmbedding X Y)
    (hcost : Tendsto (fun n => (e n).cost μ₀ ν₀) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : X ≃ᵢ Y,
      (∀ x, Tendsto (fun n => dist ((e (φ n)).left x) ((e (φ n)).right (f x)))
        atTop (𝓝 0)) ∧
      ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
        Tendsto (fun n => (e n).cost μ ν) atTop (𝓝 0) → μ.map f = ν := by
  let : SecondCountableTopology X := (e 0).isometry_left.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Y := (e 0).isometry_right.isEmbedding.secondCountableTopology
  choose q hq heq using fun n => (e n).exists_coupling_cost_eq μ₀ ν₀
  let qs (n : ℕ) : ProbabilityMeasure (X × Y) := ⟨q n, (hq n).isProbabilityMeasure⟩
  have hcost' : Tendsto (fun n => ∫⁻ p, edist ((e n).left p.1) ((e n).right p.2)
      ∂(qs n : Measure (X × Y))) atTop (𝓝 0) := by
    change Tendsto (fun n => ∫⁻ p, edist ((e n).left p.1) ((e n).right p.2)
      ∂q n) atTop (𝓝 0)
    simpa only [heq] using hcost
  obtain ⟨φ, hφ, f, _, _, halign⟩ := exists_isometryEquiv_of_coupling_cost_tendsto_zero
    μ₀ ν₀ (fun n => (e n).Space) (fun n => (e n).left) (fun n => (e n).right)
    (fun n => (e n).isometry_left) (fun n => (e n).isometry_right) qs hq hcost'
  refine ⟨φ, hφ, f, halign, ?_⟩
  intro μ ν hμν
  exact map_eq_of_pointwise_ambient_alignment μ ν (e ∘ φ) f f.continuous.measurable
    halign (hμν.comp hφ.tendsto_atTop)
end MeasureTheory.ProbabilityMeasure
