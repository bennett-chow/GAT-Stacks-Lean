/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
/-! # Distances of point approximations in changing common ambients -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Metric.CommonEmbedding
/-- Two point approximations in the same varying ambients preserve their limiting distance. -/
theorem tendsto_dist_of_ambient_approximations
    {X : Type u} [MetricSpace X] {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)]
    (e : ∀ n, CommonEmbedding X (Y n))
    (x₁ x₂ : X) (y₁ y₂ : ∀ n, Y n)
    (h₁ : Tendsto (fun n => dist ((e n).left x₁) ((e n).right (y₁ n))) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => dist ((e n).left x₂) ((e n).right (y₂ n))) atTop (𝓝 0)) :
    Tendsto (fun n => dist (y₁ n) (y₂ n)) atTop (𝓝 (dist x₁ x₂)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hsum : Tendsto (fun n => dist ((e n).left x₁) ((e n).right (y₁ n)) +
      dist ((e n).left x₂) ((e n).right (y₂ n))) atTop (𝓝 0) := by
    simpa only [add_zero] using h₁.add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => dist_nonneg)
  intro n
  have h := dist_dist_dist_le ((e n).right (y₁ n)) ((e n).right (y₂ n))
    ((e n).left x₁) ((e n).left x₂)
  simpa only [(e n).isometry_left.dist_eq, (e n).isometry_right.dist_eq, dist_comm] using h
end Metric.CommonEmbedding
