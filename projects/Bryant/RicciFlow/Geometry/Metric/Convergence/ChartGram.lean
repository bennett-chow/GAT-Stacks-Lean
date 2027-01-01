/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.UniformJets
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Intrinsic smooth metric convergence gives smooth coordinate coefficients -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Intrinsic convergence of all metric jets implies ordinary smooth convergence
of each Gram coefficient in every fixed manifold chart. -/
theorem metric_convergence_chartGram
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ R : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts g g₀ R) (x₀ : M)
    (i j : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (extChartAt I x₀).target
      (fun n => chartGramOnE (g n) x₀ i j) (chartGramOnE g₀ x₀ i j) := by
  have hU : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  intro K hK hKU p
  apply mapCPConvergenceOn_of_tendstoUniformlyOn hU hKU
    (fun n => (chartGramOnE_contDiffOn (g n) x₀ i j).of_le (by exact_mod_cast le_top))
    ((chartGramOnE_contDiffOn g₀ x₀ i j).of_le (by exact_mod_cast le_top))
  intro r _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hconv' : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t : Unit, t ∈ (univ : Set Unit) →
        metricDerivNormSupOn K r (g n) g₀ R < η := by
    intro K hK r η hη
    obtain ⟨N, hN⟩ := hconv K hK r η hη
    exact ⟨N, fun n hn _ _ => hN n hn⟩
  obtain ⟨N, hN⟩ := uniform_chartGram_jets_of_metricDerivNormSupOn
    R (fun n (_ : Unit) => g n) (fun _ => g₀) univ hconv' x₀ hK hKU r i j
    (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn y hy
  have h := hN n hn () (mem_univ _) y hy
  exact lt_of_le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using h) (by linarith)

end RicciFlow.Geometry.Metric
