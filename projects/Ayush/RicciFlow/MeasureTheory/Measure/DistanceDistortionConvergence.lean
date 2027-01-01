/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.DistanceDistortion
import RicciFlow.MeasureTheory.Measure.SupportProd
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak limits and zero sets of distance distortion
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory
/-- Integrated distance distortion is lower semicontinuous under weak convergence. -/
theorem distanceDistortion_le_liminf_of_tendsto
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {qs : ℕ → ProbabilityMeasure (X × Y)} {q : ProbabilityMeasure (X × Y)}
    (hq : Tendsto qs atTop (𝓝 q)) :
    (q : Measure (X × Y)).distanceDistortion ≤
      atTop.liminf (fun n => (qs n : Measure (X × Y)).distanceDistortion) := by
  have hp : Tendsto (fun n => (qs n).prod (qs n)) atTop (𝓝 (q.prod q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hq.prodMk_nhds hq)
  exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (q.prod q : Measure ((X × Y) × (X × Y))))
    (μs := fun n => ((qs n).prod (qs n) : Measure ((X × Y) × (X × Y))))
    (f := fun p => |dist p.1.1 p.2.1 - dist p.1.2 p.2.2|)
    (by fun_prop) (fun _ => abs_nonneg _)
    (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp ho)

/-- Zero integrated distortion forces exact distance agreement between every
pair of points in the joint measure support. -/
theorem dist_eq_of_mem_support_of_distanceDistortion_eq_zero
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (q : Measure (X × Y)) [SFinite q] (hzero : q.distanceDistortion = 0)
    {p p' : X × Y} (hp : p ∈ q.support) (hp' : p' ∈ q.support) :
    dist p.1 p'.1 = dist p.2 p'.2 := by
  have hae : ∀ᵐ z ∂q.prod q, dist z.1.1 z.2.1 = dist z.1.2 z.2.2 := by
    have h := (lintegral_eq_zero_iff
      (show Measurable (fun z : (X × Y) × (X × Y) =>
        ENNReal.ofReal |dist z.1.1 z.2.1 - dist z.1.2 z.2.2|) by fun_prop)).mp hzero
    filter_upwards [h] with z hz
    have hz' : |dist z.1.1 z.2.1 - dist z.1.2 z.2.2| = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz')
  have hclosed : IsClosed {z : (X × Y) × (X × Y) |
      dist z.1.1 z.2.1 = dist z.1.2 z.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hmem : (p, p') ∈ (q.prod q).support := by
    rw [Measure.support_prod]
    exact ⟨hp, hp'⟩
  exact Measure.support_subset_of_isClosed hclosed hae hmem
end MeasureTheory
