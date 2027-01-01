/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCharacters

/-! # Projected characters and fibers -/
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

/-- A projected affine character determines the image point.
In the reverse direction its scalar values remove the ambiguity
of the residue field embedding. -/
def nativeDiscMarkingFibersContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X) {Y : Type*} (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (b : ℂ →+* Γ(X, ⊤)),
    (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
    ∀ (V : X.Opens), IsAffineOpen V →
    ∀ (x y : Y) (hx : p (m x) ∈ V) (hy : p (m y) ∈ V),
      p (m x) = p (m y) ↔
      ∀ s : Γ(X, V), ε x (M.presheaf.germ (p ⁻¹ᵁ V) (m x) hx (p.app V s)) =
        ε y (M.presheaf.germ (p ⁻¹ᵁ V) (m y) hy (p.app V s))

open private characters_agree from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCharacters

/-- The affine comparison uses exactly the projected germs
on the given resolution. -/
theorem native_disc_marking_fibers : nativeDiscMarkingFibersContract := by
  intro M X p Y m ε _ b hb V hV x y hx hy
  let a := (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom.comp b
  let : Algebra ℂ Γ(X, V) := a.toAlgebra
  obtain ⟨e, he⟩ := native_disc_projected_values p m ε b hb V hV (fun _ => rfl) x hx
  constructor
  · intro h
    have hk := hV.fromSpec.isOpenEmbedding.injective
      (((he x hx).2.trans h).trans (he y hy).2.symm)
    have heq : e x = e y := characters_agree _ _ (congrArg PrimeSpectrum.asIdeal hk)
    intro s
    rw [← (he x hx).1, ← (he y hy).1, heq]
  intro h
  have heq : e x = e y := AlgHom.ext fun s =>
    ((he x hx).1 s).trans ((h s).trans ((he y hy).1 s).symm)
  rw [← (he x hx).2, ← (he y hy).2]
  apply congrArg hV.fromSpec
  apply PrimeSpectrum.ext
  exact congrArg (fun f : Γ(X, V) →ₐ[ℂ] ℂ => RingHom.ker f) heq

end DifferentialGeometry.PDE.RicciFlow
end
