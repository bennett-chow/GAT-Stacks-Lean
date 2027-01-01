/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.OuterVolume
import RicciFlow.Geometry.Manifold.RegularBoundaryGlobalTube

/-! # Sharp Euclidean isoperimetry for actual C1 regular domains

The independent Brunn-Minkowski lower bound is combined with one-sided
boundary tubes and finite null-overlap partitions. Almost-isometric chart
distortion tends to one. No Ricci-flow or Bamler regularity theorem is used.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace RicciFlow.Geometry.Comparison.Isoperimetry
open RicciFlow.Analysis.Integration.Measure

/-- The sharp isoperimetric inequality for a relatively compact C1 regular
Euclidean domain, using actual Riemannian volume and normalized boundary area.
Connectedness is not needed for this geometric inequality. -/
theorem isoperimetricInequality_euclidean_C1 {n : ℕ} (hn : 2 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen S)
    (hreg : RicciFlow.Geometry.Manifold.HasRegularBoundary
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 S)
    (hcompact : IsCompact (closure S)) :
    IsoperimetricInequality (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) 0 S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hfront : IsCompact (frontier S) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let A := Measure.euclideanHausdorffMeasure d (frontier S)
  have hAfin : A ≠ ⊤ := (hreg.euclideanHausdorff_frontier_lt_top hfront).ne
  have hfinite : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top).ne
  have hKbound (K : ℝ≥0) (hK : 1 < K) :
      euclideanConstant (d + 1) * volume S ^ d ≤
        ((K : ℝ≥0∞) ^ (2 * d + 2) * A) ^ (d + 1) := by
    obtain ⟨N, hN⟩ := hreg.eventually_outer_tube_volume_div_le hfront hK
    have ht : Tendsto (fun η : ℝ =>
        ((K : ℝ≥0∞) ^ (2 * d + 2) * A +
          (N : ℝ≥0∞) * (K : ℝ≥0∞) ^ (d + 2) * ENNReal.ofReal η) ^ (d + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (((K : ℝ≥0∞) ^ (2 * d + 2) * A) ^ (d + 1))) := by
      have hm := (ENNReal.continuous_const_mul
        (show (N : ℝ≥0∞) * (K : ℝ≥0∞) ^ (d + 2) ≠ ⊤ by finiteness)).tendsto 0
      have hη : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        by simpa using (ENNReal.tendsto_ofReal
          (show Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
      have ha := (tendsto_const_nhds (x := (K : ℝ≥0∞) ^ (2 * d + 2) * A)).add (hm.comp hη)
      simpa only [Function.comp_def, mul_zero, add_zero] using
        ((ENNReal.continuous_pow (d + 1)).tendsto _).comp ha
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨ε, hb, hε⟩ := ((hN η hη).and self_mem_nhdsWithin).exists
    have hslope : outerVolumeSlope S ε = volume (Metric.thickening ε S \ S) /
        ENNReal.ofReal ε := by
      rw [outerVolumeSlope, measure_sdiff (Metric.self_subset_thickening hε S)
        hopen.measurableSet.nullMeasurableSet hfinite]
    have hh := euclideanConstant_mul_volume_pow_le_outerVolumeSlope_pow hn
      hopen.measurableSet hfinite hε
    rw [hslope] at hh
    have hh' : euclideanConstant (d + 1) * volume S ^ d ≤
        (volume (Metric.thickening ε S \ S) / ENNReal.ofReal ε) ^ (d + 1) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hh
    exact hh'.trans (pow_le_pow_left' hb (d + 1))
  have htK : Tendsto (fun K : ℝ≥0 => ((K : ℝ≥0∞) ^ (2 * d + 2) * A) ^ (d + 1))
      (𝓝[>] (1 : ℝ≥0)) (𝓝 (A ^ (d + 1))) := by
    have hco : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞)) (𝓝[>] (1 : ℝ≥0)) (𝓝 1) :=
      ENNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hp := ((ENNReal.continuous_pow (2 * d + 2)).tendsto 1).comp hco
    have hm := (ENNReal.continuous_mul_const hAfin).tendsto (1 ^ (2 * d + 2))
    simpa only [Function.comp_def, one_pow, one_mul] using
      ((ENNReal.continuous_pow (d + 1)).tendsto _).comp (hm.comp hp)
  have hbound : euclideanConstant (d + 1) * volume S ^ d ≤ A ^ (d + 1) := by
    apply ge_of_tendsto htK
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact hKbound K hK
  simpa only [IsoperimetricInequality, sub_zero, ENNReal.ofReal_one, one_mul,
    finrank_euclideanSpace_fin, riemannianVolumeMeasure_euclidean_apply,
    boundaryArea_euclideanMetric, Nat.succ_eq_add_one, Nat.add_sub_cancel, A] using hbound

/-- Unconditional producer of the exact static Euclidean contract used by the
curvature-volume bridge, proved independently of Ricci flow. -/
theorem euclideanC1Isoperimetric {n : ℕ} (hn : 2 ≤ n) : EuclideanC1Isoperimetric n := by
  intro S hopen _ hreg hcompact
  exact isoperimetricInequality_euclidean_C1 hn hopen hreg hcompact

end RicciFlow.Geometry.Comparison.Isoperimetry
