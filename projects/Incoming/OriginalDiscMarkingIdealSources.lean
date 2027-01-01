/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingIdeal
import OriginalDiscMarkingGraphSources

/-! # The exact joint image in affine chart coordinates -/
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

/-- On an affine chart whose complex evaluations are realized
on the carrier, present the joint source and target coordinates
by equations in a finite tuple. -/
def nativeDiscIsoMarkingIdealContract : Prop :=
  ∀ {M : Scheme.{0}} {Y : Type*} [TopologicalSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ), nativeDiscLocalValues m ε →
    ∀ (U : M.Opens) [Algebra ℂ Γ(M, U)] (a : Y), m a ∈ U →
    ∀ e : {v : Y // m v ∈ U} → Γ(M, U) →ₐ[ℂ] ℂ, Function.Surjective e →
    (∀ v s, e v s = ε v.val (M.presheaf.germ U (m v.val) v.property s)) →
    ∀ {β γ : Type*} [Fintype β] [Fintype γ] (x : β → Γ(M, U)) (t : γ → Γ(M, U)),
    Algebra.adjoin ℂ (Set.range x ∪ Set.range t) = ⊤ →
    ∃ (d : ℕ) (i : β → Fin d) (j : γ → Fin d) (φ : Y → Fin d → ℂ)
      (S : Set (MvPolynomial (Fin d) ℂ)), ContinuousAt φ a ∧
      (∀ v : {v : Y // m v ∈ U},
        (∀ l, φ v.val (i l) = e v (x l)) ∧ (∀ l, φ v.val (j l) = e v (t l))) ∧
      ∀ z, (∀ P ∈ S, MvPolynomial.eval z P = 0) ↔ z ∈ φ '' {v | m v ∈ U}

/-- Reindex both families once. The total extension at the
chosen center agrees on the entire chart with the stalk maps. -/
theorem native_disc_iso_marking_ideal : nativeDiscIsoMarkingIdealContract := by
  intro M Y _ m ε hm U _ a ha e hsur he β γ _ _ x t hgen
  obtain ⟨E, hE, hval⟩ := hm.2 U a ha
  let d := Fintype.card (β ⊕ γ)
  let ρ : β ⊕ γ ≃ Fin d := Fintype.equivFin _
  let X := Sum.elim x t ∘ ρ.symm
  have hX : Algebra.adjoin ℂ (Set.range X) = ⊤ := by
    unfold X
    rwa [ρ.symm.surjective.range_comp, Set.Sum.elim_range]
  let φ := fun v l => E v (X l)
  have hv (v : {v : Y // m v ∈ U}) (l : Fin d) : φ v.val l = e v (X l) := by
    exact (hval v.val v.property (X l)).trans (he v (X l)).symm
  let S := {P : MvPolynomial (Fin d) ℂ | MvPolynomial.aeval X P = 0}
  refine ⟨d, ρ ∘ Sum.inl, ρ ∘ Sum.inr, φ, S, continuousAt_pi.mpr
    (fun l => hE (X l)), ?_, ?_⟩
  · intro v
    constructor <;> intro l <;> rw [hv] <;> simp [X]
  intro z
  constructor
  · intro hz
    obtain ⟨f, hf, _⟩ := (native_disc_marking_ideal X hX z).mp hz
    obtain ⟨v, rfl⟩ := hsur f
    exact ⟨v.val, v.property, funext fun l => (hv v l).trans (hf l)⟩
  rintro ⟨v, hv', rfl⟩
  intro P hP
  have h := MvPolynomial.comp_aeval_apply X (e ⟨v, hv'⟩) P
  have ht : (fun l => e ⟨v, hv'⟩ (X l)) = φ v := funext fun l => (hv ⟨v, hv'⟩ l).symm
  rw [ht, show MvPolynomial.aeval X P = 0 from hP, map_zero] at h
  exact h.symm

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_ideal))

end DifferentialGeometry.PDE.RicciFlow
end
