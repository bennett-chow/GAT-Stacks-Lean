/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed

/-! # The initial C1 input from the literal prescribed chart seed

The sealed seed-energy theorem is valid in every probability measure.
Testing it on Dirac measures yields the pointwise bound needed for the
actual source commutator costs, with the same embeddings and metrics.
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
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Each smooth compact seed has one nonnegative initial C1 bound on all
late closed rows, through exactly its prescribed comparison embeddings. -/
theorem closedTangent_compact_chart_seed_initial_gradient_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (e i))
    (hin : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hC : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ((e i).extend φ 0) ∧
        ∀ z, normGradSqFun (G i) ((e i).extend φ 0) z ≤ C := by
  obtain ⟨C,hbound⟩ := closedLine_compact_chart_seed_initial_energy g G e he hin hg hφ hC
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hbound] with i hi
  refine ⟨closedLine_compact_chart_seed_smooth (e i) (he i) (hin i) hφ hC,?_⟩
  intro z
  have hμ : IsProbabilityMeasure (Measure.dirac z) := inferInstance
  have hb := hi (Measure.dirac z) hμ
  have hb' : normGradSqFun (G i) ((e i).extend φ 0) z ≤ C := by
    simpa only [integral_dirac] using hb
  exact hb'.trans (le_max_left _ _)

end RicciFlow.VolumeDichotomy
