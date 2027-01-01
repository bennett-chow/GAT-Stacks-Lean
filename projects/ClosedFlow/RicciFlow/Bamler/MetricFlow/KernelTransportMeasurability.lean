/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.MeasureTheory.WassersteinOne.AmbientLowerSemicontinuity
/-! # Spatial measurability of transport between embedded kernel rows
This supplies the measurable integrand for Section 5 comparisons, with arbitrary
Borel metric ambient slices and without any measurability requirement in time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow
/-- The extended transport cost between two embedded kernel rows is measurable
in the pair of terminal points. Only the source slices must be complete and
separable; the common ambient may be incomplete or nonseparable. Both time gaps
may vanish, and no moment bounds or concentration assumptions are required. -/
theorem measurable_wassersteinOnePrimal_kernel_map
    {I J : Set ℝ} (F : MetricFlow.{u} I) (G : MetricFlow.{v} J)
    (s t : I) (r q : J) (hst : s ≤ t) (hrq : r ≤ q)
    {Z : Type w} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : F.Slice s → Z} {j : G.Slice r → Z} (hi : Isometry i) (hj : Isometry j) :
    Measurable (fun p : F.Slice t × G.Slice q =>
      wassersteinOnePrimal ((F.kernelProbability s t hst p.1).map i)
        ((G.kernelProbability r q hrq p.2).map j)) := by
  have hc : Continuous (fun p : F.Slice t × G.Slice q =>
      (F.kernelProbability s t hst p.1, G.kernelProbability r q hrq p.2)) :=
    ((F.continuous_kernelProbability s t hst).comp continuous_fst).prodMk
      ((G.continuous_kernelProbability r q hrq).comp continuous_snd)
  exact ((lowerSemicontinuous_wassersteinOnePrimal_map_of_isometries hi hj).comp hc).measurable
end Bamler.MetricFlow
