/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingValues

/-! # Common chart restriction at a projective point -/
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

/-- Restricting an affine coordinate to a smaller chart gives
the same projective value at every point of that open. -/
def nativeDiscMarkingLocusContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}} (i : M ⟶ Proj 𝒜)
    {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (W : M.Opens) (h : W ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (x : M) (hx : x ∈ W) (ε : M.presheaf.stalk x →+* ℂ),
    let r := Proj.awayToSection 𝒜 f ≫ i.appLE (Proj.basicOpen 𝒜 f) W h
    ε (M.presheaf.germ W x hx (r (Away.isLocalizationElem hf hg))) =
      nativeDiscProjValue 𝒜 i x ε hf (h hx) hg

/-- The two restricted representatives have the very same germ. -/
theorem native_disc_marking_locus : nativeDiscMarkingLocusContract := by
  intro σ A _ _ _ 𝒜 _ M i f g hf hg W h x hx ε r
  exact congrArg ε (M.presheaf.germ_res_apply (homOfLE h) x hx
    (i.app (Proj.basicOpen 𝒜 f) (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg))))

end DifferentialGeometry.PDE.RicciFlow
end
