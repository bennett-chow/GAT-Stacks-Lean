/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientReduction
import RicciFlow.MeasureTheory.Measure.CouplingGraph
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Transport bounds from uniformly controlled distortion
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure
/-- A coupling concentrated on a relation of distortion at most `2 * ε`
gives Gromov–Wasserstein distance at most `ε`. -/
theorem gromovWassersteinOne_le_of_coupling_distortion
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure Y))
    (R : Set (X × Y)) (hR : ∀ᵐ p ∂q, p ∈ R) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ p p' : R, |dist p.val.1 p'.val.1 - dist p.val.2 p'.val.2| ≤ 2 * ε) :
    gromovWassersteinOne μ ν ≤ ENNReal.ofReal ε := by
  let : IsProbabilityMeasure q := hq.isProbabilityMeasure
  let : Nonempty R := (show R.Nonempty from hR.exists).to_subtype
  let mZ : MetricSpace (X ⊕ Y) := glueMetricApprox
    (fun p : R => p.val.1) (fun p : R => p.val.2) ε hε hd
  let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have hi : Isometry (@Sum.inl X Y) := Isometry.of_dist_eq fun _ _ => rfl
  have hj : Isometry (@Sum.inr X Y) := Isometry.of_dist_eq fun _ _ => rfl
  have hc : (q.map (Prod.map (@Sum.inl X Y) (@Sum.inr X Y))).IsCoupling
      (μ.map (@Sum.inl X Y) : Measure (X ⊕ Y)) (ν.map (@Sum.inr X Y) : Measure (X ⊕ Y)) :=
by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      hq.map hi.continuous.measurable hj.continuous.measurable
  calc
    gromovWassersteinOne μ ν ≤ wassersteinOnePrimal (μ.map (@Sum.inl X Y)) (ν.map (@Sum.inr X Y)) :=
      gromovWassersteinOne_le_of_isometries μ ν hi hj
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂q.map (Prod.map (@Sum.inl X Y) (@Sum.inr X Y)) :=
      wassersteinOnePrimal_le_cost _ _ hc
    _ = ∫⁻ p, edist ((@Sum.inl X Y) p.1 : X ⊕ Y) ((@Sum.inr X Y) p.2) ∂q := by
      rw [lintegral_map measurable_edist (hi.continuous.measurable.prodMap
        hj.continuous.measurable)]
      rfl
    _ = ∫⁻ _p, ENNReal.ofReal ε ∂q := by
      apply lintegral_congr_ae
      filter_upwards [hR] with p hp
      rw [edist_dist]
      congr 1
      exact glueDist_glued_points (fun p : R => p.val.1) (fun p : R => p.val.2) ε ⟨p, hp⟩
    _ = ENNReal.ofReal ε := by simp
end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure
/-- A measure-preserving map with uniformly bounded distance distortion gives
a quantitative Gromov–Wasserstein estimate. -/
theorem gromovWassersteinOne_le_of_map_distortion
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {f : X → Y}
    (hf : Measurable f) (hmap : μ.map f = ν) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ x x', |dist x x' - dist (f x) (f x')| ≤ 2 * ε) :
    gromovWassersteinOne μ ν ≤ ENNReal.ofReal ε := by
  let q : Measure (X × Y) := (μ : Measure X).map (fun x => (x, f x))
  have hq : q.IsCoupling (μ : Measure X) (ν : Measure Y) := by
    have h := Measure.isCoupling_graph (μ : Measure X) hf
    change q.IsCoupling (μ : Measure X) (μ.map f : Measure Y) at h
    rwa [hmap] at h
  let R : Set (X × Y) := {p | p.2 = f p.1}
  have hR : ∀ᵐ p ∂q, p ∈ R := by
    apply (ae_map_iff (measurable_id.prodMk hf).aemeasurable
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))).mpr
    exact Eventually.of_forall fun _ => rfl
  apply gromovWassersteinOne_le_of_coupling_distortion μ ν hq R hR hε
  intro p p'
  have hp : p.val.2 = f p.val.1 := p.property
  have hp' : p'.val.2 = f p'.val.1 := p'.property
  rw [hp, hp']
  exact hd p.val.1 p'.val.1
end MeasureTheory.ProbabilityMeasure


namespace MeasureTheory.ProbabilityMeasure
/-- Two metric spaces measured by the same finite probability labels are close
when their labelled distance matrices are close. -/
theorem gromovWassersteinOne_le_of_common_finite_labels
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : ProbabilityMeasure A) (a : A → X) (b : A → Y) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ i j, |dist (a i) (a j) - dist (b i) (b j)| ≤ 2 * ε) :
    gromovWassersteinOne (ρ.map a) (ρ.map b) ≤ ENNReal.ofReal ε := by
  let q : Measure (X × Y) := (ρ : Measure A).map (fun i => (a i, b i))
  have hq : q.IsCoupling (ρ.map a : Measure X) (ρ.map b : Measure Y) :=
    ⟨Measure.fst_map_prodMk (measurable_of_finite a) (measurable_of_finite b),
      Measure.snd_map_prodMk (measurable_of_finite a) (measurable_of_finite b)⟩
  let R : Set (X × Y) := range (fun i => (a i, b i))
  have hR : ∀ᵐ p ∂q, p ∈ R := by
    apply (ae_map_iff (measurable_of_finite _).aemeasurable
      (finite_range (fun i => (a i, b i))).measurableSet).mpr
    exact Eventually.of_forall fun i => mem_range_self i
  apply gromovWassersteinOne_le_of_coupling_distortion _ _ hq R hR hε
  intro p p'
  obtain ⟨i, hi⟩ := p.property
  obtain ⟨j, hj⟩ := p'.property
  simpa only [← hi, ← hj] using hd i j
end MeasureTheory.ProbabilityMeasure
