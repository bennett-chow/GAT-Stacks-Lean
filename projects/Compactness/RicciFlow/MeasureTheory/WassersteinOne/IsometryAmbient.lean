/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Isometric transport in arbitrary ambient metric spaces

The target need not be separable. Its distance function on the measurable
product need not be globally measurable, so the proof works almost everywhere
on the separable embedded range and uses a measurable inverse there.
-/

open Set
open scoped ENNReal

namespace MeasureTheory
/-- An isometric measurable embedding preserves product transport costs,
even when the ambient distance is not globally product-measurable. -/
theorem lintegral_edist_map_prodMap_of_isometry
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    (q : Measure (X × X)) {f : X → Y} (hf : Isometry f) (he : MeasurableEmbedding f) :
    (∫⁻ p, edist p.1 p.2 ∂q.map (Prod.map f f)) = ∫⁻ p, edist p.1 p.2 ∂q := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [q.eq_zero_of_isEmpty]
    simp
  · let g := he.invFun
    have hg : Measurable g := he.measurable_invFun
    have hleft : Function.LeftInverse g f := he.leftInverse_invFun
    have hF : Measurable (Prod.map f f) := he.measurable.prodMap he.measurable
    have hmem : ∀ᵐ p ∂q.map (Prod.map f f), p.1 ∈ range f ∧ p.2 ∈ range f := by
      apply (ae_map_iff hF.aemeasurable
        (he.measurableSet_range.prod he.measurableSet_range)).mpr
      exact Filter.Eventually.of_forall (fun p => ⟨mem_range_self p.1, mem_range_self p.2⟩)
    calc
      _ = ∫⁻ p, edist (g p.1) (g p.2) ∂q.map (Prod.map f f) := by
        apply lintegral_congr_ae
        filter_upwards [hmem] with p hp
        obtain ⟨x, hx⟩ := hp.1
        obtain ⟨y, hy⟩ := hp.2
        rw [← hx, ← hy, hleft x, hleft y, hf.edist_eq]
      _ = ∫⁻ p, edist (g (f p.1)) (g (f p.2)) ∂q :=
        lintegral_map ((hg.comp measurable_fst).edist (hg.comp measurable_snd)) hF
      _ = ∫⁻ p, edist p.1 p.2 ∂q := by
        apply lintegral_congr
        intro p
        rw [hleft p.1, hleft p.2]
end MeasureTheory
namespace MeasureTheory.ProbabilityMeasure
/-- Isometric measurable embeddings preserve primal transport; only the
source is required to be separable. -/
theorem wassersteinOnePrimal_map_eq_of_separable_source
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f)
    (he : MeasurableEmbedding f) :
    wassersteinOnePrimal (μ.map f) (ν.map f) = wassersteinOnePrimal μ ν := by
  classical
  let : Nonempty X := μ.nonempty
  let g := he.invFun
  have hg : Measurable g := he.measurable_invFun
  have hleft : Function.LeftInverse g f := he.leftInverse_invFun
  have hmap (ρ : ProbabilityMeasure X) :
      ((ρ : Measure X).map f).map g = (ρ : Measure X) := by
    rw [Measure.map_map hg he.measurable, hleft.comp_eq_id, Measure.map_id]
  apply le_antisymm
  · apply le_iInf
    intro q
    apply le_iInf
    intro hq
    have hc := hq.map he.measurable he.measurable
    have hcost := wassersteinOnePrimal_le_cost (μ.map f) (ν.map f) hc
    rw [lintegral_edist_map_prodMap_of_isometry q hf he] at hcost
    exact hcost
  · apply le_iInf
    intro q
    apply le_iInf
    intro hq
    have hfg : ∀ᵐ p ∂q, p.1 ∈ range f ∧ p.2 ∈ range f := by
      have hfst : ∀ᵐ p ∂q, p.1 ∈ range f := by
        apply ae_iff.mpr
        change q (Prod.fst ⁻¹' (range f)ᶜ) = 0
        rw [← Measure.map_apply measurable_fst he.measurableSet_range.compl,
          ← Measure.fst, hq.fst_eq, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply he.measurable he.measurableSet_range.compl]
        simp
      have hsnd : ∀ᵐ p ∂q, p.2 ∈ range f := by
        apply ae_iff.mpr
        change q (Prod.snd ⁻¹' (range f)ᶜ) = 0
        rw [← Measure.map_apply measurable_snd he.measurableSet_range.compl,
          ← Measure.snd, hq.snd_eq, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply he.measurable he.measurableSet_range.compl]
        simp
      exact hfst.and hsnd
    have hcouple : (q.map (Prod.map g g)).IsCoupling (μ : Measure X) (ν : Measure X) := by
      simpa only [ProbabilityMeasure.toMeasure_map, hmap] using hq.map hg hg
    calc
      wassersteinOnePrimal μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂q.map (Prod.map g g) :=
        wassersteinOnePrimal_le_cost μ ν hcouple
      _ = ∫⁻ p, edist (g p.1) (g p.2) ∂q :=
        lintegral_map measurable_edist (hg.prodMap hg)
      _ = ∫⁻ p, edist p.1 p.2 ∂q := by
        apply lintegral_congr_ae
        filter_upwards [hfg] with p hp
        obtain ⟨x, hx⟩ := hp.1
        obtain ⟨y, hy⟩ := hp.2
        rw [← hx, ← hy, hleft x, hleft y, hf.edist_eq]
end MeasureTheory.ProbabilityMeasure
namespace MeasureTheory.ProbabilityMeasure
/-- A complete separable source has unchanged transport cost in any Borel
metric ambient space, without a separability assumption on the ambient. -/
theorem wassersteinOnePrimal_map_eq_of_complete_source
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ ν : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f) :
    wassersteinOnePrimal (μ.map f) (ν.map f) = wassersteinOnePrimal μ ν :=
  wassersteinOnePrimal_map_eq_of_separable_source μ ν hf
    hf.isClosedEmbedding.measurableEmbedding
end MeasureTheory.ProbabilityMeasure
