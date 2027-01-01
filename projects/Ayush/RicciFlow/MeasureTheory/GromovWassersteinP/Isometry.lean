/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.WassersteinP.Primal

/-!
# Invariance of `p`-transport under isometric embeddings

An isometric measurable embedding of a separable source preserves every
`p`-th power coupling cost: couplings are pushed forward along the embedding
and pulled back along a measurable inverse on its range. The ambient need not
be separable, so its distance is only used almost everywhere on the embedded
range. A complete source has a closed, hence measurable, isometric image.
This is the change-of-ambient step in the proof of journal Proposition 2.11.
-/

open Set
open scoped ENNReal

namespace MeasureTheory

/-- An isometric measurable embedding preserves product `p`-th power transport
costs, even when the ambient distance is not globally product-measurable. -/
theorem lintegral_edist_rpow_map_prodMap_of_isometry
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    (p : ℝ) (q : Measure (X × X)) {f : X → Y} (hf : Isometry f) (he : MeasurableEmbedding f) :
    (∫⁻ z, edist z.1 z.2 ^ p ∂q.map (Prod.map f f)) = ∫⁻ z, edist z.1 z.2 ^ p ∂q := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [q.eq_zero_of_isEmpty]
    simp
  · let g := he.invFun
    have hg : Measurable g := he.measurable_invFun
    have hleft : Function.LeftInverse g f := he.leftInverse_invFun
    have hF : Measurable (Prod.map f f) := he.measurable.prodMap he.measurable
    have hmem : ∀ᵐ z ∂q.map (Prod.map f f), z.1 ∈ range f ∧ z.2 ∈ range f := by
      apply (ae_map_iff hF.aemeasurable
        (he.measurableSet_range.prod he.measurableSet_range)).mpr
      exact Filter.Eventually.of_forall (fun z => ⟨mem_range_self z.1, mem_range_self z.2⟩)
    calc
      _ = ∫⁻ z, edist (g z.1) (g z.2) ^ p ∂q.map (Prod.map f f) := by
        apply lintegral_congr_ae
        filter_upwards [hmem] with z hz
        obtain ⟨x, hx⟩ := hz.1
        obtain ⟨y, hy⟩ := hz.2
        rw [← hx, ← hy, hleft x, hleft y, hf.edist_eq]
      _ = ∫⁻ z, edist (g (f z.1)) (g (f z.2)) ^ p ∂q :=
        lintegral_map (((hg.comp measurable_fst).edist (hg.comp measurable_snd)).pow_const p) hF
      _ = ∫⁻ z, edist z.1 z.2 ^ p ∂q := by
        apply lintegral_congr
        intro z
        rw [hleft z.1, hleft z.2]

end MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

/-- Isometric measurable embeddings preserve the primal `p`-transport distance
for every real exponent; only the source is required to be separable. -/
theorem wassersteinPrimal_map_eq_of_separable_source
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [SecondCountableTopology X]
    (p : ℝ) (μ ν : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f)
    (he : MeasurableEmbedding f) :
    wassersteinPrimal p (μ.map f) (ν.map f) = wassersteinPrimal p μ ν := by
  classical
  let : Nonempty X := μ.nonempty
  let g := he.invFun
  have hg : Measurable g := he.measurable_invFun
  have hleft : Function.LeftInverse g f := he.leftInverse_invFun
  have hmap (ρ : ProbabilityMeasure X) :
      ((ρ : Measure X).map f).map g = (ρ : Measure X) := by
    rw [Measure.map_map hg he.measurable, hleft.comp_eq_id, Measure.map_id]
  rw [wassersteinPrimal, wassersteinPrimal]
  congr 1
  apply le_antisymm
  · refine le_iInf fun q => le_iInf fun hq => ?_
    have hc := hq.map he.measurable he.measurable
    refine iInf_le_of_le _ (iInf_le_of_le hc ?_)
    rw [lintegral_edist_rpow_map_prodMap_of_isometry p q hf he]
  · refine le_iInf fun q => le_iInf fun hq => ?_
    have hfg : ∀ᵐ z ∂q, z.1 ∈ range f ∧ z.2 ∈ range f := by
      have hfst : ∀ᵐ z ∂q, z.1 ∈ range f := by
        apply ae_iff.mpr
        change q (Prod.fst ⁻¹' (range f)ᶜ) = 0
        rw [← Measure.map_apply measurable_fst he.measurableSet_range.compl,
          ← Measure.fst, hq.fst_eq, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply he.measurable he.measurableSet_range.compl]
        simp
      have hsnd : ∀ᵐ z ∂q, z.2 ∈ range f := by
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
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂q.map (Prod.map g g) :=
        iInf_le_of_le _ (iInf_le _ hcouple)
      _ = ∫⁻ z, edist (g z.1) (g z.2) ^ p ∂q :=
        lintegral_map (measurable_edist.pow_const p) (hg.prodMap hg)
      _ = ∫⁻ z, edist z.1 z.2 ^ p ∂q := by
        apply lintegral_congr_ae
        filter_upwards [hfg] with z hz
        obtain ⟨x, hx⟩ := hz.1
        obtain ⟨y, hy⟩ := hz.2
        rw [← hx, ← hy, hleft x, hleft y, hf.edist_eq]

/-- A complete separable source has unchanged `p`-transport distance in any
Borel metric ambient space, without a separability assumption on the
ambient. -/
theorem wassersteinPrimal_map_eq_of_complete_source
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (p : ℝ) (μ ν : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f) :
    wassersteinPrimal p (μ.map f) (ν.map f) = wassersteinPrimal p μ ν :=
  wassersteinPrimal_map_eq_of_separable_source p μ ν hf
    hf.isClosedEmbedding.measurableEmbedding

end MeasureTheory.ProbabilityMeasure
