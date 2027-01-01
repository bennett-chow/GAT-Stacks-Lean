/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPoints
import OriginalDiscMarkingFibersSources

/-! # Passage to the actual complex point fibers -/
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

/-- Transfer the marking fibers to the actual complex point map.
Connectedness here always refers to the supplied topology. -/
def nativeDiscIsoMarkingPointsContract : Prop :=
  ∀ {M Z X : Scheme.{0}} [IsIntegral M] [IsIntegral Z] [IsIntegral X]
    (r : M ⟶ Z) (u : Z ⟶ X) (U : Z.Opens) (V : X.Opens),
    Nonempty U → IsIso (r ∣_ U) → Nonempty V → IsIso (u ∣_ V) →
    let p := r ≫ u
    ∀ (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ k, v k ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (b : ℂ →+* Γ(X, ⊤)),
    (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (c : Y → OpenPartialHomeomorph Y E) (k : Y → β),
      (∀ a, a ∈ (c a).source) →
      (∀ a, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ (c a).symm)
        (fun z => ε ((c a).symm z)) (c a a) (k a)) →
      ∀ F : Y → β → β → ℂ,
        (∀ y l, (F y l l ≠ 0 ↔ (p ≫ i) (m y) ∈ Proj.basicOpen 𝒜 (v l)) ∧
          ∀ h : (p ≫ i) (m y) ∈ Proj.basicOpen 𝒜 (v l), ∀ j,
            F y j l / F y l l = nativeDiscProjValue 𝒜 (p ≫ i) (m y) (ε y) (hv l) h (hv j)) →
        (∀ y l, F y l l ≠ 0 → nativeDiscProjector (fun j => F y j l / F y l l) = F y) →
        ∀ (s : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s] [LocallyOfFiniteType s]
          [IsProper (p ≫ s)] {N : Type*}
          (A₀ : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p ≫ s = 𝟙 _})
          (B₀ : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X // f ≫ s = 𝟙 _}),
          (∀ y, m y = (A₀ y).val (IsLocalRing.closedPoint ℂ)) →
          let q := fun y => B₀.symm ⟨(A₀ y).val ≫ p, by rw [Category.assoc, (A₀ y).property]⟩
          Function.Surjective q ∧ (∀ x y, F x = F y ↔ q x = q y) ∧
          ((∀ z, IsPreconnected {y | q y = z}) → ∀ z, IsPreconnected {y | F y = z})

/-- Apply the same point correspondence to the normalized
marking, leaving the actual connectedness assertion explicit. -/
theorem native_disc_iso_marking_points : nativeDiscIsoMarkingPointsContract 𝒜 := by
  intro M Z X _ _ _ r u U V hU hr hV hu p i _ β _ _ v hv had Y _ _ m ε _ b hb
    E _ _ c k hc hi F hF hn s _ _ _ N A₀ B₀ hm q
  obtain ⟨hs, he⟩ := native_disc_marking_points r u U V hU hr hV hu m s A₀ B₀ hm
  have hf := native_disc_iso_marking_fibers 𝒜 p i v hv had m ε b hb c k hc hi F hF hn
  have hh (x y) : F x = F y ↔ q x = q y := (hf x y).trans (he x y).symm
  refine ⟨hs, hh, ?_⟩
  intro h z
  by_cases hz : z ∈ Set.range F
  · obtain ⟨x, rfl⟩ := hz
    simp only [hh]
    exact h (q x)
  have hem : {y | F y = z} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hz ⟨y, hy⟩
  rw [hem]
  exact isPreconnected_empty

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_points))

end DifferentialGeometry.PDE.RicciFlow
end
