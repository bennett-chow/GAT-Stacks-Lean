/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# Weak upper semicontinuity of closed-ball mass
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure

/-- Closed-ball mass is right-continuous in the radius. -/
theorem tendsto_measure_closedBall_radius_right {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) (x : X) (r : ℝ) :
    Tendsto (fun R : ℝ => (μ : Measure X) (closedBall x R))
      (𝓝[>] r) (𝓝 ((μ : Measure X) (closedBall x r))) := by
  have hset : (⋂ R > r, closedBall x R) = closedBall x r := by
    ext y
    simp only [mem_iInter, mem_closedBall]
    exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h,
      fun h R hR => h.trans hR.le⟩
  have ht := tendsto_measure_biInter_gt (μ := (μ : Measure X))
      (s := fun R : ℝ => closedBall x R)
      (fun R _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun i j _ hij => closedBall_subset_closedBall hij)
      ⟨r + 1, by linarith, measure_ne_top _ _⟩
  change Tendsto (fun R : ℝ => (μ : Measure X) (closedBall x R))
      (𝓝[>] r) (𝓝 ((μ : Measure X) (⋂ R > r, closedBall x R))) at ht
  rw [hset] at ht
  exact ht

/-- The mass of a fixed closed set is upper semicontinuous for weak convergence. -/
theorem upperSemicontinuous_measure_closed {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {F : Set X} (hF : IsClosed F) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure X => (μ : Measure X) F) := by
  intro μ b hb
  exact eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (μ := μ) tendsto_id hF).trans_lt hb)

/-- Closed-ball mass is jointly upper semicontinuous in the probability and center. -/
theorem upperSemicontinuous_measure_closedBall {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (r : ℝ) :
    UpperSemicontinuous
      (fun p : ProbabilityMeasure X × X => (p.1 : Measure X) (closedBall p.2 r)) := by
  rintro ⟨μ, x⟩ b hb
  have hev := (tendsto_measure_closedBall_radius_right μ x r).eventually (isOpen_Iio.mem_nhds hb)
  obtain ⟨R, hRb, hR⟩ := (hev.and self_mem_nhdsWithin).exists
  have hR' : r < R := hR
  have hweak : ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ, (ν : Measure X) (closedBall x R) < b :=
    upperSemicontinuous_measure_closed isClosed_closedBall μ b hRb
  have hcenter : ∀ᶠ y in 𝓝 x, dist y x < R - r :=
    (Metric.ball_mem_nhds x (by linarith : 0 < R - r))
  have h1 : ∀ᶠ p : ProbabilityMeasure X × X in 𝓝 (μ,x),
      (p.1 : Measure X) (closedBall x R) < b ∧ dist p.2 x < R - r := by
    simpa only [nhds_prod_eq] using hweak.prod_mk hcenter
  filter_upwards [h1] with p hp
  exact (measure_mono (closedBall_subset_closedBall' (by linarith [hp.2]))).trans_lt hp.1
end MeasureTheory.ProbabilityMeasure
