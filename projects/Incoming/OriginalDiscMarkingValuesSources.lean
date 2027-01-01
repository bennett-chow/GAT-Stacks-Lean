/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingValues
import OriginalDiscMarkingBaseSources

/-! # Equations from generation up to constant evaluations -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

/-- Use pointwise generation on the given carrier. Keep both
families as the original sections evaluated in their own slots. -/
def nativeDiscIsoMarkingValuesContract : Prop :=
  ∀ {M : Scheme.{0}} {Y : Type*} [TopologicalSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ), nativeDiscLocalValues m ε →
    ∀ (U : M.Opens) [Algebra ℂ Γ(M, U)] (a : Y), m a ∈ U →
    ∀ e : {v : Y // m v ∈ U} → Γ(M, U) →ₐ[ℂ] ℂ, Function.Surjective e →
    (∀ v s, e v s = ε v.val (M.presheaf.germ U (m v.val) v.property s)) →
    ∀ {β γ : Type*} [Fintype β] [Fintype γ] (x : β → Γ(M, U)) (t : γ → Γ(M, U)),
    (∀ T : Subring Γ(M, U), (∀ s, (∃ c : ℂ, ∀ v, e v s = c) → s ∈ T) →
      (∀ l, x l ∈ T) → (∀ l, t l ∈ T) → ∀ s, s ∈ T) →
    ∃ (d : ℕ) (i : β → Fin d) (j : γ → Fin d) (φ : Y → Fin d → ℂ)
      (S : Set (MvPolynomial (Fin d) ℂ)), ContinuousAt φ a ∧
      (∀ v : {v : Y // m v ∈ U},
        (∀ l, φ v.val (i l) = e v (x l)) ∧ (∀ l, φ v.val (j l) = e v (t l))) ∧
      ∀ z, (∀ P ∈ S, MvPolynomial.eval z P = 0) ↔ z ∈ φ '' {v | m v ∈ U}

/-- Transfer pointwise generation through one finite reindexing
and the original chart extension. -/
theorem native_disc_iso_marking_values : nativeDiscIsoMarkingValuesContract := by
  intro M Y _ m ε hm U _ a ha e hsur he β γ _ _ x t hgen
  obtain ⟨E, hE, hval⟩ := hm.2 U a ha
  let d := Fintype.card (β ⊕ γ)
  let ρ : β ⊕ γ ≃ Fin d := Fintype.equivFin _
  let X := Sum.elim x t ∘ ρ.symm
  have hX : ∀ T : Subring Γ(M, U), (∀ s, (∃ c : ℂ, ∀ v, e v s = c) → s ∈ T) →
      (∀ l, X l ∈ T) → ∀ s, s ∈ T := by
    intro T hT h
    refine hgen T hT ?_ ?_
    · exact fun l => by simpa [X] using h (ρ (Sum.inl l))
    exact fun l => by simpa [X] using h (ρ (Sum.inr l))
  obtain ⟨S, hS⟩ := native_disc_marking_values e X hsur hX
  let φ := fun v l => E v (X l)
  have hv (v : {v : Y // m v ∈ U}) (l : Fin d) : φ v.val l = e v (X l) := by
    exact (hval v.val v.property (X l)).trans (he v (X l)).symm
  refine ⟨d, ρ ∘ Sum.inl, ρ ∘ Sum.inr, φ, S, continuousAt_pi.mpr
    (fun l => hE (X l)), ?_, ?_⟩
  · intro v
    constructor <;> intro l <;> rw [hv] <;> simp [X]
  intro z
  rw [hS]
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v.val, v.property, funext fun l => (hv v l).trans (h l)⟩
  rintro ⟨v, h, rfl⟩
  exact ⟨⟨v, h⟩, fun l => (hv ⟨v, h⟩ l).symm⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_values))

end DifferentialGeometry.PDE.RicciFlow
end
