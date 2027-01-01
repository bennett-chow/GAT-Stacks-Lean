/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInitialAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeTangentRegularity

/-! # Dirichlet graph approximation on a regular sublevel -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Recover the ambient approximation, including convergence of the
squared Laplacian integral, from the actual sublevel trace. -/
def nativeSublevelApproximationContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    ∀ u : M → ℝ, nativeSublevelTrace g ρ l u → nativeDirichletApproximation g ρ l u

/-- Localize the zero-trace problem, use the flat half-space graph
density for the normalized operator, and return to the original metric. -/
theorem native_sublevel_approximation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelApproximationContract g := by
  intro ρ l hc hr u ht
  apply native_sublevel_graph g ρ l hc hr u ht
  apply (native_sublevel_density g ρ l hc hr u ht).2
  refine native_sublevel_local g ρ l hc hr ?_ u ht
  refine native_inward_graph g ?_ ρ l hc hr
  intro n
  apply native_inward_volume n
  intro h
  obtain ⟨hc', hp, L, he⟩ := native_inward_normal n h
  exact native_inward_reduction n (native_flat_slice_density n (native_tangent_density n).2)
    h hc' hp L he

end DifferentialGeometry.PDE.RicciFlow
end
