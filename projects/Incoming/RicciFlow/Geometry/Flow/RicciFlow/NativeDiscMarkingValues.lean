/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingBase

/-! # Polynomial relations in the algebra of evaluated functions -/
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

/-- Relations in the algebra of evaluated functions characterize
all tuples. Section values need not separate ring elements. -/
def nativeDiscMarkingValuesContract : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {Y ι : Type*}
    (e : Y → A →ₐ[ℂ] ℂ) (x : ι → A), Function.Surjective e →
    (∀ T : Subring A, (∀ a, (∃ c : ℂ, ∀ v, e v a = c) → a ∈ T) →
      (∀ l, x l ∈ T) → ∀ a, a ∈ T) →
    ∃ S : Set (MvPolynomial ι ℂ), ∀ z : ι → ℂ,
      (∀ P ∈ S, MvPolynomial.eval z P = 0) ↔ ∃ v, ∀ l, e v (x l) = z l

/-- Work in the image of simultaneous evaluation. A character
on this image pulls back to a character on the given ring. -/
theorem native_disc_marking_values : nativeDiscMarkingValuesContract := by
  intro A _ _ Y ι e x he hgen
  let f : A →ₐ[ℂ] (Y → ℂ) := AlgHom.pi e
  let q := f.rangeRestrict
  let r := q ∘ x
  let B := Algebra.adjoin ℂ (Set.range r)
  have hB : B = ⊤ := by
    have hs : ∀ a, q a ∈ B := by
      refine hgen (B.toSubring.comap q.toRingHom) ?_ ?_
      · rintro a ⟨c, hc⟩
        have hq : q a = algebraMap ℂ f.range c := Subtype.ext (funext hc)
        change q a ∈ B
        rw [hq]
        exact B.algebraMap_mem c
      exact fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    apply top_unique
    intro b _
    obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective b
    exact hs a
  refine ⟨{P | MvPolynomial.aeval r P = 0}, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨d, hd, _⟩ := (native_disc_marking_ideal r hB z).mp hz
    obtain ⟨v, hv⟩ := he (d.comp q)
    refine ⟨v, fun l => ?_⟩
    rw [hv]
    exact hd l
  rintro ⟨v, hv⟩ P hP
  let d := (Pi.evalAlgHom ℂ (fun _ : Y => ℂ) v).comp f.range.val
  have h := MvPolynomial.comp_aeval_apply r d P
  have h₀ : (fun l => d (r l)) = z := funext hv
  rw [h₀, show MvPolynomial.aeval r P = 0 from hP, _root_.map_zero] at h
  exact h.symm

end DifferentialGeometry.PDE.RicciFlow
end
