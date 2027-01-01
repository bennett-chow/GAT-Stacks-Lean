/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import RicciFlow.MeasureTheory.Measure.DistanceDistortionConvergence

/-!
# Zero-distortion couplings and measure-preserving isometries
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.ProbabilityMeasure
/-- A zero-distortion coupling of full-support probabilities on complete
separable metric spaces is the graph measure of a measure-preserving isometry. -/
theorem exists_isometryEquiv_graph_of_distanceDistortion_eq_zero
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ν : Measure Y).IsOpenPosMeasure]
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure Y))
    (hzero : q.distanceDistortion = 0) :
    ∃ e : X ≃ᵢ Y, μ.map e = ν ∧
      q = (μ : Measure X).map (fun x => (x, e x)) := by
  classical
  let : IsProbabilityMeasure q := hq.isProbabilityMeasure
  let R := q.support
  let : CompleteSpace R := Measure.isClosed_support.isComplete.completeSpace_coe
  let f : R → X := fun p => p.val.1
  let g : R → Y := fun p => p.val.2
  have hd (p p' : R) : dist p.val.1 p'.val.1 = dist p.val.2 p'.val.2 :=
    dist_eq_of_mem_support_of_distanceDistortion_eq_zero q hzero p.property p'.property
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro p p'
    change dist p.val.1 p'.val.1 = dist p.val p'.val
    rw [Prod.dist_eq, hd p p', max_self]
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro p p'
    change dist p.val.2 p'.val.2 = dist p.val p'.val
    rw [Prod.dist_eq, hd p p', max_self]
  have hsurjf : Surjective f := by
    have hc : IsClosed (range f) := hf.isClosedEmbedding.isClosed_range
    have ha : ∀ᵐ x ∂(μ : Measure X), x ∈ range f := by
      rw [← hq.fst_eq]
      apply (ae_map_iff measurable_fst.aemeasurable hc.measurableSet).mpr
      filter_upwards [q.support_mem_ae] with p hp
      exact ⟨⟨p, hp⟩, rfl⟩
    have hs := Measure.support_subset_of_isClosed hc ha
    rw [Measure.support_eq_univ] at hs
    intro x
    exact hs (mem_univ x)
  have hsurjg : Surjective g := by
    have hc : IsClosed (range g) := hg.isClosedEmbedding.isClosed_range
    have ha : ∀ᵐ y ∂(ν : Measure Y), y ∈ range g := by
      rw [← hq.snd_eq]
      apply (ae_map_iff measurable_snd.aemeasurable hc.measurableSet).mpr
      filter_upwards [q.support_mem_ae] with p hp
      exact ⟨⟨p, hp⟩, rfl⟩
    have hs := Measure.support_subset_of_isClosed hc ha
    rw [Measure.support_eq_univ] at hs
    intro y
    exact hs (mem_univ y)
  let ef : R ≃ᵢ X := ⟨Equiv.ofBijective f ⟨hf.injective, hsurjf⟩, hf⟩
  let eg : R ≃ᵢ Y := ⟨Equiv.ofBijective g ⟨hg.injective, hsurjg⟩, hg⟩
  let e := ef.symm.trans eg
  have he (p : R) : e p.val.1 = p.val.2 := by
    change eg (ef.symm (ef p)) = eg p
    rw [ef.symm_apply_apply]
  have hae : ∀ᵐ p ∂q, e p.1 = p.2 := by
    filter_upwards [q.support_mem_ae] with p hp
    exact he ⟨p, hp⟩
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    change (μ : Measure X).map e = (ν : Measure Y)
    rw [← hq.fst_eq, Measure.fst, Measure.map_map e.continuous.measurable measurable_fst,
      ← hq.snd_eq]
    exact Measure.map_congr hae
  · rw [← hq.fst_eq, Measure.fst,
      Measure.map_map (show Measurable (fun x : X => (x, e x)) from
        measurable_id.prodMk e.continuous.measurable) measurable_fst]
    symm
    calc
      q.map ((fun x => (x, e x)) ∘ Prod.fst) = q.map id := by
        apply Measure.map_congr
        filter_upwards [hae] with p hp
        exact Prod.ext rfl hp
      _ = q := Measure.map_id
end MeasureTheory.ProbabilityMeasure
