/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Pulling couplings back through measurable embeddings
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.ProbabilityMeasure
/-- Every coupling of embedded probabilities pulls back to a coupling of the
original measures, and pushing it forward recovers the exact joint measure. -/
theorem exists_isCoupling_pullback
    {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {f : X → Z} {g : Y → W} (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    {q : Measure (Z × W)}
    (hq : q.IsCoupling (μ.map f : Measure Z) (ν.map g : Measure W)) :
    ∃ r : Measure (X × Y), r.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      r.map (Prod.map f g) = q := by
  classical
  let : Nonempty X := μ.nonempty
  let : Nonempty Y := ν.nonempty
  let fi := hf.invFun
  let gi := hg.invFun
  have hfi : Measurable fi := hf.measurable_invFun
  have hgi : Measurable gi := hg.measurable_invFun
  have hμ : (μ.map f : Measure Z).map fi = (μ : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hfi hf.measurable,
      hf.leftInverse_invFun.comp_eq_id, Measure.map_id]
  have hν : (ν.map g : Measure W).map gi = (ν : Measure Y) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hgi hg.measurable,
      hg.leftInverse_invFun.comp_eq_id, Measure.map_id]
  refine ⟨q.map (Prod.map fi gi), ?_, ?_⟩
  · simpa only [hμ, hν] using hq.map hfi hgi
  · have hfst : ∀ᵐ p ∂q, p.1 ∈ range f := by
      apply ae_iff.mpr
      change q (Prod.fst ⁻¹' (range f)ᶜ) = 0
      rw [← Measure.map_apply measurable_fst hf.measurableSet_range.compl,
        ← Measure.fst, hq.fst_eq, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hf.measurable hf.measurableSet_range.compl]
      simp
    have hsnd : ∀ᵐ p ∂q, p.2 ∈ range g := by
      apply ae_iff.mpr
      change q (Prod.snd ⁻¹' (range g)ᶜ) = 0
      rw [← Measure.map_apply measurable_snd hg.measurableSet_range.compl,
        ← Measure.snd, hq.snd_eq, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hg.measurable hg.measurableSet_range.compl]
      simp
    rw [Measure.map_map (hf.measurable.prodMap hg.measurable) (hfi.prodMap hgi)]
    calc
      q.map (Prod.map f g ∘ Prod.map fi gi) = q.map id := by
        apply Measure.map_congr
        filter_upwards [hfst, hsnd] with p hp1 hp2
        obtain ⟨x, hx⟩ := hp1
        obtain ⟨y, hy⟩ := hp2
        apply Prod.ext
        · change f (fi p.1) = p.1
          rw [← hx]
          exact congrArg f (hf.leftInverse_invFun x)
        · change g (gi p.2) = p.2
          rw [← hy]
          exact congrArg g (hg.leftInverse_invFun y)
      _ = q := Measure.map_id
end MeasureTheory.ProbabilityMeasure
