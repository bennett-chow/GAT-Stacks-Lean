/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRetract

/-! # Returning from the affine image -/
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

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- A local left inverse on the source returns all sufficiently
nearby points of any subset of the column image. -/
def nativeDiscMarkingReturnContract : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {β : Type*} [Fintype β] (F : Y → β → β → ℂ), Continuous F → Function.Injective F →
    ∀ (l : β) (A : Set Y),
    let u := fun y j => F y j l / F y l l
    (∀ y ∈ A, F y l l ≠ 0 ∧ nativeDiscProjector (u y) = F y) →
    ∀ {E : Type*} [TopologicalSpace E] (c : OpenPartialHomeomorph Y E)
      (x : Y) (r : (β → ℂ) → E),
      x ∈ A → x ∈ c.source → (∀ᶠ y in 𝓝 x, r (u y) = c y) →
      ∀ᶠ z in 𝓝[u '' A] (u x), c.symm (r z) ∈ A ∧ u (c.symm (r z)) = z

/-- Compactness turns the injective source projector into an
embedding. Reconstructing it is continuous in the ratio tuple. -/
theorem native_disc_marking_return : nativeDiscMarkingReturnContract := by
  intro Y _ _ β _ F hF hi l A u hu E _ c x r hx hc hr
  have h₀ : u x l ≠ 0 := div_ne_zero (hu x hx).1 (hu x hx).1
  have ht : Tendsto nativeDiscProjector (𝓝 (u x)) (𝓝 (F x)) := by
    rw [← (hu x hx).2]
    exact (native_disc_projector _ l h₀).1.continuousAt
  have hnear : {y | y ∈ c.source ∧ r (u y) = c y} ∈ 𝓝 x :=
    inter_mem (c.open_source.mem_nhds hc) hr
  rw [(hF.isClosedEmbedding hi).isInducing.nhds_eq_comap, Filter.mem_comap] at hnear
  obtain ⟨V, hV, hs⟩ := hnear
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ht hV)] with z hz hz'
  obtain ⟨y, hy, rfl⟩ := hz
  change nativeDiscProjector (u y) ∈ V at hz'
  rw [(hu y hy).2] at hz'
  obtain ⟨hys, he⟩ := hs (show y ∈ F ⁻¹' V from hz')
  rw [he, c.left_inv hys]
  exact ⟨hy, rfl⟩

end DifferentialGeometry.PDE.RicciFlow
end
