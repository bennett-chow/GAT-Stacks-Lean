/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Filter.UniformSmallness
import RicciFlow.MeasureTheory.Measure.SupportThickening
/-! # Uniform transfer after a positive thickening
Support inclusion transfers almost-full mass after any fixed thickening.
The reference measure need not dominate the target measure.
-/
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory
/-- Full support gives a uniform small-mass tolerance after a fixed positive thickening. -/
theorem exists_pos_compl_thickening_bound_of_support
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ]
    (hsupport : ∀ᵐ x ∂μ, x ∈ ν.support)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W : Set X, ν Wᶜ ≤ ENNReal.ofReal δ →
      μ (Metric.thickening η W)ᶜ < ENNReal.ofReal ε := by
  exact ENNReal.exists_pos_bound_of_sequence_tendsto_zero
    (fun W : Set X => ν Wᶜ) (fun W : Set X => μ (Metric.thickening η W)ᶜ)
    (fun W hW => tendsto_measure_compl_thickening_of_support μ ν hsupport atTop W hW hη) hε

/-- Support inclusion gives the uniform thickening tolerance in a Lindelof space. -/
theorem exists_pos_compl_thickening_bound_of_support_subset
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [HereditarilyLindelofSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    (hsupport : μ.support ⊆ ν.support)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W : Set X, ν Wᶜ ≤ ENNReal.ofReal δ →
      μ (Metric.thickening η W)ᶜ < ENNReal.ofReal ε :=
  exists_pos_compl_thickening_bound_of_support μ ν
    ((show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae).mono fun _ hx => hsupport hx) hη hε
end MeasureTheory
