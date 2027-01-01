/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingGraph

/-! # Polynomial relations of affine generators -/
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

/-- The relations of a generating family characterize exactly
its complex values, with a unique evaluation on the algebra. -/
def nativeDiscMarkingIdealContract : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} (x : ι → A),
    Algebra.adjoin ℂ (Set.range x) = ⊤ →
    let S := {P : MvPolynomial ι ℂ | MvPolynomial.aeval x P = 0}
    ∀ z : ι → ℂ, (∀ P ∈ S, MvPolynomial.eval z P = 0) ↔
      ∃! e : A →ₐ[ℂ] ℂ, ∀ i, e (x i) = z i

/-- Descend evaluation through the surjective presentation map.
The same surjectivity gives uniqueness, including repeated generators. -/
theorem native_disc_marking_ideal : nativeDiscMarkingIdealContract := by
  intro A _ _ ι x hx S z
  let f : MvPolynomial ι ℂ →ₐ[ℂ] A := MvPolynomial.aeval x
  let g : MvPolynomial ι ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval z
  have hf : Function.Surjective f := by
    intro a
    change a ∈ f.range
    rw [show f.range = _ from MvPolynomial.aeval_range x, hx]
    exact Algebra.mem_top
  have comp (e : A →ₐ[ℂ] ℂ) (he : ∀ i, e (x i) = z i) (P : MvPolynomial ι ℂ) :
      e (f P) = g P := by
    change e (MvPolynomial.aeval x P) = MvPolynomial.aeval z P
    rw [MvPolynomial.comp_aeval_apply, funext he]
  constructor
  · intro h
    have hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom :=
      fun P hP => h P hP
    let e := AlgHom.liftOfSurjective f hf g hk
    have hl (P : MvPolynomial ι ℂ) : e (f P) = g P :=
      AlgHom.liftOfSurjective_apply f hf g hk P
    refine ⟨e, ?_, ?_⟩
    · intro i
      simpa only [f, g, MvPolynomial.aeval_X] using hl (MvPolynomial.X i)
    intro d hd
    apply AlgHom.ext
    intro a
    obtain ⟨P, rfl⟩ := hf a
    exact (comp d hd P).trans (hl P).symm
  rintro ⟨e, he, _⟩ P hP
  change f P = 0 at hP
  change g P = 0
  rw [← comp e he, hP, _root_.map_zero]

end DifferentialGeometry.PDE.RicciFlow
end
