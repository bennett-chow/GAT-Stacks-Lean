/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Alignment
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientUniverse
/-! # Identification through arbitrary varying metric ambients -/
open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology
universe u v
namespace MeasureTheory.ProbabilityMeasure

/-- Pointwise ambient alignment and vanishing mapped transport force the actual
pushforward identity, without ambient completeness, separability or universe assumptions. -/
theorem map_eq_of_pointwise_alignment_in_arbitrary_ambients
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (Z : ℕ → Type v) [∀ n, MetricSpace (Z n)]
    [∀ n, MeasurableSpace (Z n)] [∀ n, BorelSpace (Z n)]
    (i : ∀ n, X → Z n) (j : ∀ n, Y → Z n)
    (hi : ∀ n, Isometry (i n)) (hj : ∀ n, Isometry (j n))
    (f : X → Y) (hf : Measurable f)
    (halign : ∀ x, Tendsto (fun n => dist (i n x) (j n (f x))) atTop (𝓝 0))
    (hcost : Tendsto (fun n => wassersteinOnePrimal (μ.map (i n)) (ν.map (j n)))
      atTop (𝓝 0)) : μ.map f = ν := by
  choose e k hk hki hkj using fun n =>
    Metric.CommonEmbedding.exists_isometric_model_of_isometries (hi n) (hj n)
  apply map_eq_of_pointwise_ambient_alignment μ ν e f hf
  · intro x
    have heq (n : ℕ) : dist ((e n).left x) ((e n).right (f x)) = dist (i n x) (j n (f x)) := by
      calc
        _ = dist (k n ((e n).left x)) (k n ((e n).right (f x))) :=
          ((hk n).dist_eq _ _).symm
        _ = _ := congrArg₂ dist (congrFun (hki n) x) (congrFun (hkj n) (f x))
    simpa only [heq] using halign x
  · have heq (n : ℕ) : (e n).cost μ ν = wassersteinOnePrimal (μ.map (i n)) (ν.map (j n)) := by
      have h := wassersteinOnePrimal_map_eq_of_complete_source
        (μ.map (e n).left) (ν.map (e n).right) (hk n)
      rw [ProbabilityMeasure.map_map μ (hk n).continuous.measurable
        (e n).isometry_left.continuous.measurable,
        ProbabilityMeasure.map_map ν (hk n).continuous.measurable
        (e n).isometry_right.continuous.measurable, hki n, hkj n] at h
      exact h.symm
    simpa only [heq] using hcost
end MeasureTheory.ProbabilityMeasure
