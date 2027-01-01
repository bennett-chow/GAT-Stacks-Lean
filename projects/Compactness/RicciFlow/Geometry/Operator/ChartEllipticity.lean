/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.LinearAlgebra.Matrix.UniformEllipticity
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula

/-! # Eventual ellipticity of the actual inverse metric in a fixed chart -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {X E H M : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Uniform convergence of the actual inverse-metric components on a compact
parameter set supplies a common eventual ellipticity constant in that chart.
The input matrices are Hermitian because they come from the same actual metrics. -/
theorem exists_eventual_chart_inverse_gram_ellipticity
    {K : Set X} (hK : IsCompact K)
    (g : ℕ → X → SmoothRiemannianMetric I M) (g₀ : X → SmoothRiemannianMetric I M)
    (α : M) (y : X → E) (hy : ∀ x ∈ K, y x ∈ (extChartAt I α).target)
    (hcont : ∀ i j, ContinuousOn (fun x => chartInvGramOnE (g₀ x) α i j (y x)) K)
    (hconv : ∀ i j, TendstoUniformlyOn
      (fun n x => chartInvGramOnE (g n x) α i j (y x))
      (fun x => chartInvGramOnE (g₀ x) α i j (y x)) atTop K) :
    (∀ n x, x ∈ K →
      (Matrix.of (fun i j => chartInvGramOnE (g n x) α i j (y x))).IsHermitian) ∧
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ x ∈ K,
      ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      ell * (∑ i, z i ^ 2) ≤
        ∑ i, ∑ j, chartInvGramOnE (g n x) α i j (y x) * z i * z j := by
  refine ⟨fun n x hx => (chartInvGramOnE_posDef (g n x) α (hy x hx)).isHermitian, ?_⟩
  exact RicciFlow.Analysis.Matrix.exists_eventual_uniform_coordinate_ellipticity hK
    (fun n x => Matrix.of (fun i j => chartInvGramOnE (g n x) α i j (y x)))
    (fun x => Matrix.of (fun i j => chartInvGramOnE (g₀ x) α i j (y x)))
    hcont (fun x hx => chartInvGramOnE_posDef (g₀ x) α (hy x hx)) hconv

end RicciFlow.Geometry.Operator
