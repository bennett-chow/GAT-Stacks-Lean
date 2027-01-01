/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Neighborhood mass bounds from coupling costs

A point outside a thickening can be coupled to a point inside the original
set only at a cost at least the thickening radius.
-/

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- A coupling bounds the mass outside a thickened measurable set. -/
theorem IsCoupling.measure_compl_thickening_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} {q : Measure (X × X)}
    (hq : q.IsCoupling μ ν) {K : Set X} (hK : MeasurableSet K) {r : ℝ} (hr : 0 < r) :
    μ (Metric.thickening r K)ᶜ ≤ ν Kᶜ +
      (∫⁻ p, edist p.1 p.2 ∂q) / ENNReal.ofReal r := by
  have hsub : Prod.fst ⁻¹' (Metric.thickening r K)ᶜ ⊆
      (Prod.snd ⁻¹' Kᶜ) ∪ {p : X × X | ENNReal.ofReal r ≤ edist p.1 p.2} := by
    intro p hp
    by_cases hy : p.2 ∈ K
    · apply Or.inr
      change ENNReal.ofReal r ≤ edist p.1 p.2
      apply le_of_not_gt
      intro hd
      exact hp ((Metric.mem_thickening_iff_exists_edist_lt K p.1).mpr ⟨p.2, hy, hd⟩)
    · exact Or.inl hy
  calc
    μ (Metric.thickening r K)ᶜ = q (Prod.fst ⁻¹' (Metric.thickening r K)ᶜ) := by
      rw [← hq.fst_eq, Measure.fst, Measure.map_apply measurable_fst
        Metric.isOpen_thickening.measurableSet.compl]
    _ ≤ q (Prod.snd ⁻¹' Kᶜ) + q {p : X × X | ENNReal.ofReal r ≤ edist p.1 p.2} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ν Kᶜ + (∫⁻ p, edist p.1 p.2 ∂q) / ENNReal.ofReal r := by
      have hs : q (Prod.snd ⁻¹' Kᶜ) = ν Kᶜ := by
        rw [← hq.snd_eq, Measure.snd, Measure.map_apply measurable_snd hK.compl]
      rw [hs]
      exact add_le_add le_rfl (meas_ge_le_lintegral_div
        (f := fun p : X × X => edist p.1 p.2) (by fun_prop) (by positivity)
        ENNReal.ofReal_ne_top)

end MeasureTheory.Measure
