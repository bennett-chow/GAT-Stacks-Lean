/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSpan

/-! # A global section for each degree-zero element -/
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

/-- Degree-zero coefficients on arbitrary smaller opens are
restrictions of one and the same global section. -/
def nativeDiscMarkingBaseContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) (a : 𝒜 0),
    ∃ u : Γ(M, ⊤), ∀ (f : A) (_ : f ∈ 𝒜 1) (W : M.Opens)
      (h : W ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 f),
      let r := Proj.awayToSection 𝒜 f ≫ i.appLE (Proj.basicOpen 𝒜 f) W h
      r (algebraMap (𝒜 0) (Away 𝒜 f) a) =
        M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op u

/-- Pull back along the structure morphism before restricting.
The affine comparison then works for every smaller open. -/
theorem native_disc_marking_base : nativeDiscMarkingBaseContract := by
  intro σ A _ _ _ 𝒜 _ M i a
  let g := Proj.toSpecZero 𝒜
  let z := (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a
  refine ⟨(i ≫ g).appLE ⊤ ⊤ (by simp) z, ?_⟩
  intro f hf W h r
  let V := Proj.basicOpen 𝒜 f
  have he : (i ≫ g).appLE ⊤ ⊤ (by simp) ≫ M.presheaf.map (homOfLE
      (show W ≤ ⊤ from le_top)).op = g.appLE ⊤ V (by simp) ≫ i.appLE V W h :=
    ((i ≫ g).appLE_map (U := ⊤) (V := ⊤) (by simp)
      (homOfLE (show W ≤ ⊤ from le_top)).op).trans
        (Scheme.Hom.appLE_comp_appLE i g ⊤ V W (by simp) h).symm
  have hb := ConcreteCategory.congr_hom (native_disc_proj_base 𝒜 f hf).1 a
  rw [← CommRingCat.comp_apply, he, CommRingCat.comp_apply]
  exact congrArg (i.appLE V W h) hb.symm

end DifferentialGeometry.PDE.RicciFlow
end
