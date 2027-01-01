/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFinitePhysicalSeedEnergy
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Uniform amplitude and initial energy for a compact sum on the prescribed charts -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Compact smooth tests from finitely many physical charts have uniformly bounded
sum and uniformly bounded initial energy against every moving probability measure. -/
theorem closedLine_finite_chart_seed_sum_initial_bounds {J : Type*} [Fintype J]
    {d : J → ℕ} {M : J → Type*} [∀ j, TopologicalSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (d j))) (M j)]
    [∀ j, IsManifold (𝓡 (d j)) ∞ (M j)] [∀ j, T2Space (M j)]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : ∀ j, SmoothRiemannianMetric (𝓡 (d j)) (M j))
    (e : ∀ j, ℕ → M j → N) (de : ∀ j i, IsLocalDiffeomorph (𝓡 (d j)) 𝓘(ℝ, E) ∞ (e j i))
    (ie : ∀ j i, Injective (e j i))
    (metric : ∀ j, MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e j i)
      (de j i)) (g j) (g j))
    (f : ∀ j, M j → ℝ) (smooth : ∀ j, ContMDiff (𝓡 (d j)) 𝓘(ℝ) ∞ (f j))
    (compact : ∀ j, HasCompactSupport (f j)) :
    let F i z := ∑ j, (e j i).extend (f j) 0 z
    ∃ B C : ℝ, (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i) ∧ ∀ x, |F i x| ≤ B) ∧
      ∀ᶠ i in atTop, ∀ μ : Measure N, IsProbabilityMeasure μ →
        (∫ z, normGradSqFun (G i) (F i) z ∂μ) ≤ C := by
  classical
  apply closedLine_finite_seed_sum_uniform_bounds G (fun j i => (e j i).extend (f j) 0)
    (fun j i => closedLine_compact_chart_seed_smooth _ (de j i) (ie j i) (smooth j) (compact j))
  · intro j
    obtain ⟨B,bnd⟩ := (compact j).exists_bound_of_continuousOn (smooth j).continuous.continuousOn
    refine ⟨max 0 B,fun i z => ?_⟩
    by_cases hz : z ∈ range (e j i)
    · obtain ⟨x,rfl⟩ := hz
      rw [(ie j i).extend_apply]
      by_cases hx : x ∈ tsupport (f j)
      · exact (bnd x hx).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
        exact le_max_left _ _
    · rw [extend_apply' _ (0 : N → ℝ) _ hz,Pi.zero_apply,abs_zero]
      exact le_max_left _ _
  · exact fun j => closedLine_compact_chart_seed_initial_energy (g j) G (e j) (de j) (ie j)
      (metric j) (smooth j) (compact j)

end RicciFlow.VolumeDichotomy
