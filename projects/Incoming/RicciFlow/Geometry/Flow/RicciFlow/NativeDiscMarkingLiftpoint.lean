/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingZariski

/-! # Actual point maps on the common isomorphism open -/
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

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- A chart family on a specified collection of distinct complex points.
There is no hypothesis about images of the comparison maps. -/
def nativeDiscPointCharts {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (i : X ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) : Prop :=
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  Function.Injective r ∧
    ∃ ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ, (∀ y, IsLocalHom (ε y)) ∧
      ∀ p : V, let c := chartAt F p
        ∀ z ∈ c.target, ∃ b, ∀ᶠ x in 𝓝 z,
          nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) x b

/-- Transport an open through the locus where the actual morphism
is an isomorphism. The lift is unique as a map of schemes. -/
def nativeDiscMarkingLiftpointContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X) (U : M.Opens),
    ∃ D : X.Opens, (∀ x : M, p x ∈ D ↔ x ∈ U ∧
      ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O)) ∧
    ∀ z : Spec (CommRingCat.of ℂ) ⟶ X, z (IsLocalRing.closedPoint ℂ) ∈ D →
      ∃! y : Spec (CommRingCat.of ℂ) ⟶ M, y ≫ p = z

open private iso_compact_shrink from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIsoCompact
open private disc_shrink_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal

/-- Use the entire inverse image of a shrunk open. A map from the
spectrum of the field lifts into that open, and the restriction square
then gives uniqueness of the lift as a morphism. -/
theorem native_disc_marking_liftpoint : nativeDiscMarkingLiftpointContract := by
  intro M X p U
  let B : Set X := {z | ∃ O : X.Opens, z ∈ O ∧ IsIso (p ∣_ O) ∧ p ⁻¹ᵁ O ≤ U}
  have hb : IsOpen B := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨O, hz, hi, hu⟩
    exact ⟨O, fun _ hx => ⟨O, hx, hi, hu⟩, O.isOpen, hz⟩
  refine ⟨⟨B, hb⟩, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨O, hx, hi, hU⟩
      exact ⟨hU hx, O, hx, hi⟩
    rintro ⟨hx, O, ho, hi⟩
    obtain ⟨W, hw, hw'⟩ := iso_compact_shrink p x U hx O ho
    exact ⟨W ⊓ O, ⟨hw, ho⟩, disc_shrink_iso p (show W ⊓ O ≤ O from inf_le_right),
      fun _ h => hw' h.1⟩
  rintro z ⟨O, ho, hi, _⟩
  have hr : Set.range z ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    obtain rfl := Subsingleton.elim x (IsLocalRing.closedPoint ℂ)
    exact ⟨⟨_, ho⟩, rfl⟩
  let l := IsOpenImmersion.lift O.ι z hr
  have hl : l ≫ O.ι = z := IsOpenImmersion.lift_fac _ _ _
  refine ⟨l ≫ inv (p ∣_ O) ≫ (p ⁻¹ᵁ O).ι, ?_, ?_⟩
  · change (l ≫ inv (p ∣_ O) ≫ (p ⁻¹ᵁ O).ι) ≫ p = z
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, hl]
  intro y hy
  have sq := isPullback_morphismRestrict p O
  have he : l ≫ O.ι = y ≫ p := hl.trans hy.symm
  let a := sq.lift l y he
  have ha : a ≫ (p ∣_ O) = l := sq.lift_fst _ _ _
  have hb' : a ≫ (p ⁻¹ᵁ O).ι = y := sq.lift_snd _ _ _
  rw [← ha, Category.assoc, IsIso.hom_inv_id_assoc, hb']

end DifferentialGeometry.PDE.RicciFlow
end
