/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInverse

/-! # Compact separation for uniform graph neighborhoods -/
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

/-- Compact separation turns a parametrized image into uniform
realization near all centers of one smaller neighborhood. -/
def nativeDiscMarkingGraphContract : Prop :=
  ∀ {R A B : Type*} [TopologicalSpace R] [CompactSpace R]
    [TopologicalSpace A] [T2Space A] [MetricSpace B]
    (G : R → A) (φ : R → B) (P : B → A) (a : R) (O V : Set R),
    Continuous G → Function.Injective G → ContinuousAt φ a → ContinuousAt P (φ a) →
    a ∈ O → (∀ v ∈ O, P (φ v) = G v) → V ∈ 𝓝 a →
    ∃ U ∈ 𝓝 a, U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ v ∈ U, dist (φ v) (φ a) ≤ δ ∧
        ∀ z, dist z (φ v) ≤ δ → z ∈ φ '' O → ∃ b ∈ V, φ b = z

/-- The image of the complement of the larger open misses
the source center. Pull its open complement back once. -/
theorem native_disc_marking_graph : nativeDiscMarkingGraphContract := by
  intro R A B _ _ _ _ _ G φ P a O V hG hi hφ hP ha he hV
  let K := G '' (interior V)ᶜ
  have hK : IsClosed K :=
    (isOpen_interior.isClosed_compl.isCompact.image hG).isClosed
  have h₀ : P (φ a) ∈ Kᶜ := by
    rw [he a ha]
    rintro ⟨v, hv, hv'⟩
    exact hv (hi hv' ▸ mem_interior_iff_mem_nhds.mpr hV)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (hP.preimage_mem_nhds (hK.isOpen_compl.mem_nhds h₀))
  have hδ : 0 < r / 3 := by positivity
  refine ⟨V ∩ φ ⁻¹' Metric.closedBall (φ a) (r / 3), inter_mem hV
    (hφ.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hδ)), inter_subset_left,
    r / 3, hδ, ?_⟩
  intro v hv
  have hd : dist (φ v) (φ a) ≤ r / 3 := hv.2
  refine ⟨hd, ?_⟩
  rintro z hz ⟨b, hb, rfl⟩
  have hsep : P (φ b) ∉ K := hr' (show φ b ∈ Metric.ball (φ a) r by
    rw [Metric.mem_ball]
    linarith [dist_triangle (φ b) (φ v) (φ a)])
  rw [he b hb] at hsep
  refine ⟨b, interior_subset ?_, rfl⟩
  by_contra hbad
  exact hsep ⟨b, hbad, rfl⟩

end DifferentialGeometry.PDE.RicciFlow
end
