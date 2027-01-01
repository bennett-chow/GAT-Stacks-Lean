/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Integrated distance distortion of a joint measure
-/

open MeasureTheory Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.Measure
/-- The L1 distortion of a joint measure: average absolute difference between
the two coordinate distances for two independent joint samples. -/
noncomputable def distanceDistortion
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] (q : Measure (X × Y)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal |dist p.1.1 p.2.1 - dist p.1.2 p.2.2| ∂q.prod q
/-- The distortion of a probability joint measure is at most twice its
cross-distance cost in any common isometric ambient space. -/
theorem distanceDistortion_le
    {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MetricSpace Z]
    (q : Measure (X × Y)) [IsProbabilityMeasure q]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    q.distanceDistortion ≤ 2 * ∫⁻ p, edist (f p.1) (g p.2) ∂q := by
  have hm : Measurable (fun p : X × Y => edist (f p.1) (g p.2)) :=
    (hf.continuous.comp continuous_fst).edist (hg.continuous.comp continuous_snd) |>.measurable
  have hpoint (p p' : X × Y) :
      ENNReal.ofReal |dist p.1 p'.1 - dist p.2 p'.2| ≤
        edist (f p.1) (g p.2) + edist (f p'.1) (g p'.2) := by
    have h := dist_dist_dist_le (f p.1) (f p'.1) (g p.2) (g p'.2)
    rw [hf.dist_eq, hg.dist_eq, Real.dist_eq] at h
    simpa only [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist] using
      ENNReal.ofReal_le_ofReal h
  calc
    q.distanceDistortion ≤ ∫⁻ p, edist (f p.1.1) (g p.1.2) +
        edist (f p.2.1) (g p.2.2) ∂q.prod q := lintegral_mono fun p => hpoint p.1 p.2
    _ = 2 * ∫⁻ p, edist (f p.1) (g p.2) ∂q := by
      rw [lintegral_prod (fun p : (X × Y) × (X × Y) =>
        edist (f p.1.1) (g p.1.2) + edist (f p.2.1) (g p.2.2))
        (by exact ((hm.comp measurable_fst).add (hm.comp measurable_snd)).aemeasurable)]
      simp_rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      rw [lintegral_add_left hm]
      simp [two_mul]
end MeasureTheory.Measure
