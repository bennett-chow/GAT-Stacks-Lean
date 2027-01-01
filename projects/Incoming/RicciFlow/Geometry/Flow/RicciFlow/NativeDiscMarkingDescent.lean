/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingGreen

/-! # The least upper semicontinuous majorant on the target -/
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

/-- The least upper semicontinuous majorant downstairs is
the fiber maximum. It agrees pointwise on each preconnected
fiber on which the given function is constant. -/
def nativeDiscMarkingDescentContract : Prop :=
  ∀ {Y N : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace N] [T2Space N]
    (q : Y → N) (H : Y → ℝ) (Ω : Set Y), Continuous q → Function.Surjective q →
    UpperSemicontinuous H →
    (∀ F : Y → ℝ, UpperSemicontinuous F → (∀ y ∈ Ω, H y ≤ F y) → H ≤ F) →
    (∀ z, IsPreconnected {y | q y = z} →
      ∀ y, q y = z → ∀ w, q w = z → H y = H w) →
    ∃ h : N → ℝ, UpperSemicontinuous h ∧
      (∀ z, ∃ y, q y = z ∧ H y = h z) ∧ (∀ y, H y ≤ h (q y)) ∧
      (∀ u : N → ℝ, UpperSemicontinuous u → (∀ y ∈ Ω, H y ≤ u (q y)) → h ≤ u) ∧
      ∀ z, IsPreconnected {y | q y = z} → ∀ y, q y = z → H y = h z

/-- The upper level sets of the maximum are closed images.
Minimality upstairs then gives minimality on the target. -/
theorem native_disc_marking_descent : nativeDiscMarkingDescentContract := by
  intro Y N _ _ _ _ q H Ω hq hs hH hmin hc
  have hm (z : N) : ∃ y, q y = z ∧ ∀ w, q w = z → H w ≤ H y := by
    have hz : IsClosed {y | q y = z} := isClosed_eq hq continuous_const
    obtain ⟨y, hy, he⟩ := (hH.upperSemicontinuousOn _).exists_isMaxOn
      (show {w | q w = z}.Nonempty from hs z) hz.isCompact
    exact ⟨y, hy, fun w hw => he hw⟩
  choose p hp hmax using hm
  let h := H ∘ p
  have hle (y) : H y ≤ h (q y) := hmax _ y rfl
  refine ⟨h, ?_, fun z => ⟨p z, hp z, rfl⟩, hle, ?_, ?_⟩
  · apply upperSemicontinuous_iff_isClosed_preimage.mpr
    intro r
    have he : h ⁻¹' Ici r = q '' (H ⁻¹' Ici r) := by
      ext z
      constructor
      · exact fun hz => ⟨p z, hz, hp z⟩
      · rintro ⟨y, hy, rfl⟩
        exact le_trans (show r ≤ H y from hy) (hle y)
    rw [he]
    exact hq.isClosedMap _ (hH.isClosed_preimage r)
  · intro u hu hmaj z
    have he : H ≤ u ∘ q := hmin _ (hu.comp hq) hmaj
    change H (p z) ≤ u z
    simpa only [Function.comp_apply, hp] using he (p z)
  · exact fun z hcon y hy => hc z hcon y hy (p z) (hp z)

end DifferentialGeometry.PDE.RicciFlow
end
