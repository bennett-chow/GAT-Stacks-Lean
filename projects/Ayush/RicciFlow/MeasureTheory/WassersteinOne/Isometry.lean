/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Invariance of primal transport under isometric embeddings

A measurable inverse on the range pulls every target coupling back to the
source. Both marginals force almost every pair to lie in that range, where
the distance is unchanged. Completeness of the source supplies the measurable
embedding condition automatically through closedness of its image.
-/

open Set
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- An isometric measurable embedding preserves the primal transport distance. -/
theorem wassersteinOnePrimal_map_eq_of_measurableEmbedding
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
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
  · simpa only [ENNReal.coe_one, one_mul] using wassersteinOnePrimal_map_le μ ν hf.lipschitzWith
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

/-- Isometric embeddings of complete metric spaces preserve transport distance. -/
theorem wassersteinOnePrimal_map_eq
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [CompleteSpace X]
    (μ ν : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f) :
    wassersteinOnePrimal (μ.map f) (ν.map f) = wassersteinOnePrimal μ ν :=
  wassersteinOnePrimal_map_eq_of_measurableEmbedding μ ν hf
    hf.isClosedEmbedding.measurableEmbedding

end MeasureTheory.ProbabilityMeasure
