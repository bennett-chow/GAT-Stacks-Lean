/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Full support and measure restriction identities on closed metric subspaces. -/

noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory.Measure

theorem support_comap_subtype_eq_univ
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) {K : Set A} (hK : IsClosed K) (hsupp : μ.support = K) :
    (μ.comap (Subtype.val : K → A)).support = univ := by
  have hmap : (μ.comap (Subtype.val : K → A)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe hK.measurableSet]
    apply restrict_eq_self_of_ae_mem
    rw [ae_iff, ← hsupp]
    exact μ.measure_compl_support
  apply eq_univ_of_forall
  intro x
  apply (Metric.nhds_basis_ball).mem_measureSupport.mpr
  intro r hr
  have hpos : 0 < μ (ball (x : A) r) :=
    (mem_support_iff_forall (x : A)).mp (hsupp.symm ▸ x.property) _ (ball_mem_nhds _ hr)
  rw [← hmap, map_apply measurable_subtype_coe measurableSet_ball] at hpos
  simpa only [(isometry_subtype_coe : Isometry (Subtype.val : K → A)).preimage_ball] using hpos

theorem map_comap_subtype_eq_restrict_of_ambient
    {A B : Type*} [MetricSpace A] [MetricSpace B] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (μ : Measure A) (ν : Measure B) {L : Set A} {K : Set B}
    (hK : IsClosed K) (hν : ν.support = K)
    (j : L → K) (hj : Continuous j) (p : K) (r : ℝ)
    (h : (μ.comap (Subtype.val : L → A)).map (fun x => (j x : B)) =
      ν.restrict (ball (p : B) r)) :
    (μ.comap (Subtype.val : L → A)).map j =
      (ν.comap (Subtype.val : K → B)).restrict (ball p r) := by
  have hmap : (ν.comap (Subtype.val : K → B)).map Subtype.val = ν := by
    rw [map_comap_subtype_coe hK.measurableSet]
    apply restrict_eq_self_of_ae_mem
    rw [ae_iff, ← hν]
    exact ν.measure_compl_support
  apply (MeasurableEmbedding.subtype_coe hK.measurableSet).map_injective
  rw [map_map measurable_subtype_coe hj.measurable]
  change (μ.comap (Subtype.val : L → A)).map (fun x => (j x : B)) = _
  rw [h]
  conv_lhs =>
    rw [← hmap, restrict_map measurable_subtype_coe measurableSet_ball,
      (isometry_subtype_coe : Isometry (Subtype.val : K → B)).preimage_ball]
end MeasureTheory.Measure

namespace MeasureTheory.FiniteMeasure

theorem map_comap_restrict_ball_of_isometry
    {A Y : Type*} [MetricSpace A] [PseudoMetricSpace Y]
    [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace A] [BorelSpace Y]
    (L : NonemptyCompacts A) (μ : FiniteMeasure A)
    (k : L → Y) (hk : Isometry k) (p : L) (r : ℝ) :
    ((μ.restrict (ball (p : A) r)).comap (Subtype.val : L → A)).map k =
      ((μ.comap (Subtype.val : L → A)).map k).restrict (ball (k p) r) := by
  apply FiniteMeasure.toMeasure_injective
  simp only [toMeasure_map, toMeasure_comap, restrict_measure_eq]
  have hc := (MeasurableEmbedding.subtype_coe L.isCompact.measurableSet).comap_restrict
    (μ : Measure A) (ball (p : A) r)
  change (((μ : Measure A).restrict (ball (p : A) r)).comap
    (Subtype.val : L → A)).map k = _
  calc
    _ = (((μ : Measure A).comap (Subtype.val : L → A)).restrict (ball p r)).map k := by
      exact congrArg (fun ρ : Measure L => ρ.map k) hc
    _ = _ := by
      rw [Measure.restrict_map hk.continuous.measurable measurableSet_ball, hk.preimage_ball]
end MeasureTheory.FiniteMeasure
