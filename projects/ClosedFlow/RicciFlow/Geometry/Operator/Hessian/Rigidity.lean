/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
/-!
# Rigidity

Compact connected Hessian rigidity via the actual Laplacian trace.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth function with zero actual Hessian is constant on a closed connected
manifold, by its Laplacian trace and compact harmonic rigidity. -/
theorem exists_eq_const_of_hessian_eq_zero [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hz : ∀ y, hessTensorAt g f y = 0) : ∃ c : ℝ, ∀ y, f y = c := by
  apply DifferentialGeometry.Analysis.Laplacian.exists_eq_const_of_laplacian_eq_zero g ⟨f,hf⟩
  intro y
  rw [← laplacian_levi_eq g hf y, lap_eq_hess_on g isOpen_univ hf.contMDiffOn (mem_univ y), hz y]
  simp [metricTracePair0SAt,inner0S,MetricFiberData.inner]

end RicciFlow.Geometry.Operator
