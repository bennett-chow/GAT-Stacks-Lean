/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Integrability of distance to a set

The distance function is bounded by the norm plus its value at the origin.
This supplies the integrability needed to pass between real and extended
nonnegative squared-distance integrals in affine approximation.
-/

open scoped ENNReal
namespace MeasureTheory
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] {p : ℝ≥0∞} {f : Ω → E}

/-- Distance to any set preserves finite-measure `Lᵖ` membership. -/
theorem MemLp.infDist (hf : MemLp f p μ) (s : Set E) :
    MemLp (fun x ↦ Metric.infDist (f x) s) p μ := by
  apply (hf.norm.add (memLp_const (Metric.infDist (0 : E) s))).mono'
    ((Metric.continuous_infDist_pt s).comp_aestronglyMeasurable hf.aestronglyMeasurable)
  filter_upwards [] with x
  simpa only [Pi.add_apply, Real.norm_of_nonneg Metric.infDist_nonneg,
    dist_zero_right, add_comm] using
    (Metric.infDist_le_infDist_add_dist (x := f x) (y := 0) (s := s))

/-- A finite second moment makes squared distance to any set integrable. -/
theorem MemLp.integrable_sq_infDist (hf : MemLp f 2 μ) (s : Set E) :
    Integrable (fun x ↦ Metric.infDist (f x) s ^ 2) μ :=
  (hf.infDist s).integrable_sq

end MeasureTheory
