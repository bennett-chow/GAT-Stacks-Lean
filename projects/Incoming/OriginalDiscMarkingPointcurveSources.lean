/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurve
import OriginalDiscMarkingPointdetSources

/-! # Isomorphisms and the actual marking for curves -/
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

open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction

universe uChart uResolution

/-- Isomorphisms and the actual marking for curves. -/
def nativeDiscIsoMarkingPointcurveContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (w : ι → A), (∀ i, w i ∈ 𝒜 1) →
    Algebra.adjoin (𝒜 0) (Set.range w) = ⊤ →
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') [IsSeparated π]
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s']
      [LocallyOfFiniteType (π ≫ s')] [IsProper ((p₀ ≫ π) ≫ s')]
      (f : X' ⟶ Spec (CommRingCat.of (𝒜 0))) [IsSeparated f]
      (j : M ⟶ Proj 𝒜) [IsClosedImmersion j],
      (p₀ ≫ π) ≫ f = j ≫ Proj.toSpecZero 𝒜 →
      (∃ O : X.Opens, Nonempty O ∧ IsIso (p₀ ∣_ O)) →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
        (pts : Y ≃ {g : Spec (CommRingCat.of ℂ) ⟶ M // g ≫ (p₀ ≫ π) ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      nativeDiscPointDimension m 1 →
      ∀ {δ : Type*} (D₀ : δ → M.Opens) (z : δ → M),
      (∀ i, (D₀ i : Set M) = (closure {z i})ᶜ) →
      (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      IsIso p₀ ∧ IsIso π ∧ nativeDiscPointDomain p₀ m = ⊤ ∧ IsEmpty δ ∧
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {g : Spec (CommRingCat.of ℂ) ⟶ X' // g ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm
        ⟨(pts y).val ≫ (p₀ ≫ π), by rw [Category.assoc, (pts y).property]⟩
      Continuous q → ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
        ∀ a : N, {y | q y = a} = {e.symm a}

/-- Both maps and the original continuous marking on a curve. -/
theorem native_disc_iso_marking_pointcurve :
    nativeDiscIsoMarkingPointcurveContract 𝒜 := by
  intro ι _ w hw hgen M X X' _ _ _ p₀ π _ s' _ _ _ f _ j _ he hO hV hn hn' Y _ _ pts m
    hdim δ D₀ z hz hD
  obtain ⟨O, hO, hi⟩ := hO
  obtain ⟨V, hV, hi'⟩ := hV
  have hcl : ∀ t : M, IsClosed {t} → t ∈ Set.range m := by
    intro t ht
    obtain ⟨y, h⟩ := (pts.trans (pointEquivClosedPoint ((p₀ ≫ π) ≫ s'))).surjective ⟨t, ht⟩
    exact ⟨y, congrArg Subtype.val h⟩
  have : LocallyOfFiniteType (p₀ ≫ π ≫ s') := by
    rw [← Category.assoc]
    exact inferInstanceAs (LocallyOfFiniteType ((p₀ ≫ π) ≫ s'))
  have hp : IsIso p₀ := by
    obtain ⟨x, hx, _, hl⟩ := native_disc_projective_locus 𝒜 w hw hgen p₀ (π ≫ f) j
      ((Category.assoc p₀ π f).symm.trans he) O hO hi
    exact native_disc_marking_pointcurve p₀ (π ≫ s') O hO hi hn m hcl hdim x
      ⟨hx, fun U hU _ t => (hl U hU t).2⟩
  have hcomp : IsIso (p₀ ≫ π) := by
    have h : IsIso ((p₀ ≫ π) ∣_ V) := by
      rw [morphismRestrict_comp]
      exact IsIso.comp_isIso (f := p₀ ∣_ π ⁻¹ᵁ V) (h := π ∣_ V)
    obtain ⟨x, hx, _, hl⟩ := native_disc_projective_locus 𝒜 w hw hgen (p₀ ≫ π) f j he V hV h
    exact native_disc_marking_pointcurve (p₀ ≫ π) s' V hV h hn' m hcl hdim x
      ⟨hx, fun U hU _ t => (hl U hU t).2⟩
  have hπ : IsIso π := IsIso.of_isIso_comp_left p₀ π
  have hall (t : M) : ∃ U : X.Opens, p₀ t ∈ U ∧ IsIso (p₀ ∣_ U) :=
    ⟨⊤, by simp, inferInstance⟩
  refine ⟨hp, hπ, ?_, ?_, ?_⟩
  · apply top_unique
    intro y _
    change y ∈ interior {y | ∃ U : X.Opens, p₀ (m y) ∈ U ∧ IsIso (p₀ ∣_ U)}
    exact mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun y => hall (m y))
  · refine ⟨fun i => ?_⟩
    have hd : z i ∈ (D₀ i : Set M) := (hD _).mpr (hall _) i
    rw [hz] at hd
    exact hd (subset_closure (Set.mem_singleton _))
  intro N _ _ tar q hq
  have bij : Function.Bijective q := by
    constructor
    · intro x y h
      apply pts.injective
      apply Subtype.ext
      apply (cancel_mono (p₀ ≫ π)).mp
      exact congrArg Subtype.val (tar.symm.injective h)
    · intro a
      let b := (tar a).val ≫ inv (p₀ ≫ π)
      have hb : b ≫ (p₀ ≫ π) = (tar a).val := by simp [b]
      have hs : b ≫ (p₀ ≫ π) ≫ s' = 𝟙 _ := by
        rw [← Category.assoc, hb, (tar a).property]
      refine ⟨pts.symm ⟨b, hs⟩, ?_⟩
      apply tar.injective
      unfold q
      rw [tar.apply_symm_apply]
      apply Subtype.ext
      simp only [pts.apply_symm_apply]
      exact hb
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q bij) hq
  refine ⟨e, fun _ => rfl, fun a => ?_⟩
  ext y
  exact e.toEquiv.eq_symm_apply.symm

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointcurve))

end DifferentialGeometry.PDE.RicciFlow
end
