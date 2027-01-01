/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketInitialChartTest
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTest

/-! # Uniform true terminal data for the original adjoint dual

The same compact chart test has one amplitude cap on every transplanted
row, and one eventual C1 cap from the literal metric comparison. Neither
bound is supplied as an additional analytic premise.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]

/-- The actual compact terminal seeds have a common amplitude and an
eventual actual gradient-square cap. The embeddings and source metrics
are exactly those of the supplied smooth metric comparison. -/
theorem closedTangent_compact_chart_dual_terminal_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (e i))
    (hin : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) (hC : HasCompactSupport ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ i z, |(e i).extend ψ 0 z| ≤ A) ∧
      ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ((e i).extend ψ 0) ∧
        ∀ z, normGradSqFun (G i) ((e i).extend ψ 0) z ≤ C := by
  classical
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨C,hC₀,hgrad⟩ := closedTangent_compact_chart_seed_initial_gradient_bound
    g G e he hin hg hψ hC
  have hψbound (x : M) : |ψ x| ≤ max B 0 := by
    by_cases hx : x ∈ tsupport ψ
    · have hh : |ψ x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
      exact hh.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact le_max_right _ _
  refine ⟨max B 0,le_max_right _ _,C,hC₀,?_,hgrad⟩
  intro i z
  by_cases hz : ∃ x, e i x = z
  · obtain ⟨x,rfl⟩ := hz
    rw [(hin i).extend_apply]
    exact hψbound x
  · have heq : (e i).extend ψ 0 z = 0 :=
      Function.extend_apply' (f := e i) ψ (0 : N → ℝ) z hz
    rw [heq,abs_zero]
    exact le_max_right _ _

end RicciFlow.VolumeDichotomy
