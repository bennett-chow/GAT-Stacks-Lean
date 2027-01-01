/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSeparate

/-! # Inverse bounds for joint tuples -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Retain the same inverse bound after adjoining coordinates
and reindexing the source ratios in a joint tuple. -/
def nativeDiscMarkingAtlasContract : Prop :=
  ∀ {R ι : Type*} [MetricSpace R] [Fintype ι] {d : ℕ}
    (φ : R → Fin d → ℂ) (ψ : R → ι → ℂ) (i : ι → Fin d)
    (O V : Set R) (H : ℝ), 0 ≤ H →
    (∀ y ∈ O ∩ V, ∀ l, ψ y l = φ y (i l)) →
    (∀ y ∈ V, ∀ z ∈ V, dist y z ≤ H * dist (ψ y) (ψ z)) →
    ∀ y ∈ O ∩ V, ∀ z ∈ O ∩ V, dist y z ≤ H * dist (φ z) (φ y)

/-- The joint tuple dominates each old coordinate in sup norm.
Reverse the distance on the joint tuple to match the sampling test. -/
theorem native_disc_marking_atlas : nativeDiscMarkingAtlasContract := by
  intro R ι _ _ d φ ψ i O V H hH he h y hy z hz
  refine (h y hy.2 z hz.2).trans (mul_le_mul_of_nonneg_left ?_ hH)
  rw [dist_comm (φ z)]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro l
  rw [he y hy l, he z hz l]
  exact dist_le_pi_dist (φ y) (φ z) (i l)

end DifferentialGeometry.PDE.RicciFlow
end
