/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcomposition
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Dense opens and relative graph of the given morphism -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open CategoryTheory.Limits

/-- Agreement of the actual morphism with an isomorphism on dense opens. -/
def nativeDiscPointBirational {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  ∃ b : X.PartialIso Y, b.source.ι ≫ f = b.iso.hom ≫ b.target.ι

/-- Relate the dense-open interface to restriction over a whole target open.
The relative embedding is the graph of the same morphism in the given model. -/
def nativeDiscMarkingPointbirationalContract : Prop :=
  ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y),
    ((∃ V : Y.Opens, Nonempty V ∧ IsIso (f ∣_ V)) → nativeDiscPointBirational f) ∧
    (IsSeparated f →
      (∀ b : X.PartialIso Y, b.source.ι ≫ f = b.iso.hom ≫ b.target.ι →
        IsIso (f ∣_ b.target)) ∧
      (nativeDiscPointBirational f ↔ ∃ V : Y.Opens, Nonempty V ∧ IsIso (f ∣_ V))) ∧
    (∀ {Z : Scheme.{0}} (g : Y ⟶ Z), nativeDiscPointBirational f →
      nativeDiscPointBirational g → nativeDiscPointBirational (f ≫ g)) ∧
    ∀ {P S : Scheme.{0}} (u : P ⟶ S) (v : Y ⟶ S) [IsSeparated v]
      (j : X ⟶ P) [IsClosedImmersion j], f ≫ v = j ≫ u →
      ∃ k : X ⟶ pullback u v, IsClosedImmersion k ∧
        k ≫ pullback.fst u v = j ∧ k ≫ pullback.snd u v = f

/-- Separatedness promotes agreement on dense opens to the full inverse image.
Use the inverse of the supplied isomorphism over the very same target open. -/
theorem native_disc_marking_pointbirational :
    nativeDiscMarkingPointbirationalContract := by
  intro X Y _ _ f
  have forward : (∃ V : Y.Opens, Nonempty V ∧ IsIso (f ∣_ V)) →
      nativeDiscPointBirational f := by
    rintro ⟨V, ⟨v⟩, hv⟩
    obtain ⟨x, -⟩ := (f ∣_ V).surjective v
    refine ⟨⟨f ⁻¹ᵁ V, (f ⁻¹ᵁ V).isOpen.dense ⟨_, x.property⟩,
      V, V.isOpen.dense ⟨_, v.property⟩, asIso (f ∣_ V)⟩, ?_⟩
    exact (morphismRestrict_ι f V).symm
  refine ⟨forward, ?_, ?_, ?_⟩
  · intro hf
    have fullIso (b : X.PartialIso Y) (hb : b.source.ι ≫ f = b.iso.hom ≫ b.target.ι) :
        IsIso (f ∣_ b.target) := by
      let i := b.iso.inv ≫ b.source.ι
      have hh : i ≫ f = b.target.ι := by
        unfold i
        rw [Category.assoc, hb, b.iso.inv_hom_id_assoc]
      have sq := isPullback_morphismRestrict f b.target
      have h : 𝟙 _ ≫ b.target.ι = i ≫ f := by rw [Category.id_comp, hh]
      let s := sq.lift (𝟙 _) i h
      have hs : s ≫ f ∣_ b.target = 𝟙 _ := sq.lift_fst _ _ h
      have hs' : s ≫ (f ⁻¹ᵁ b.target).ι = i := sq.lift_snd _ _ h
      have := AlgebraicGeometry.Opens.isDominant_ι b.dense_source
      have : IsDominant (s ≫ (f ⁻¹ᵁ b.target).ι) := by
        rw [hs']
        unfold i
        infer_instance
      have := IsDominant.of_comp_of_isOpenImmersion s (f ⁻¹ᵁ b.target).ι
      have : IsSeparated ((f ∣_ b.target) ≫ b.target.ι) := by
        rw [morphismRestrict_ι]
        infer_instance
      have := IsSeparated.of_comp (f ∣_ b.target) b.target.ι
      refine ⟨s, ext_of_isDominant_of_isSeparated (f ∣_ b.target) ?_ s ?_, hs⟩
      · rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
      · rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
    refine ⟨fullIso, ?_, forward⟩
    rintro ⟨b, hb⟩
    exact ⟨b.target, b.dense_target.nonempty.to_subtype, fullIso b hb⟩
  · rintro Z g ⟨b, hb⟩ ⟨c, hc⟩
    have hx : b.IsOver (f ≫ g) g := by
      unfold Scheme.PartialIso.IsOver
      rw [← Category.assoc, ← hb, Category.assoc]
    have hy : c.IsOver g (𝟙 _) := by
      unfold Scheme.PartialIso.IsOver
      rw [Category.comp_id, hc]
    refine ⟨b.trans c, ?_⟩
    have ht := hx.trans hy
    unfold Scheme.PartialIso.IsOver at ht
    rw [Category.comp_id] at ht
    exact ht.symm
  · intro P S u v _ j _ hh
    let k := pullback.lift j f hh.symm
    have hfst : k ≫ pullback.fst u v = j := pullback.lift_fst _ _ _
    have : IsClosedImmersion (k ≫ pullback.fst u v) := by
      rw [hfst]
      infer_instance
    exact ⟨k, IsClosedImmersion.of_comp k (pullback.fst u v), hfst, pullback.lift_snd _ _ _⟩

end DifferentialGeometry.PDE.RicciFlow
end
