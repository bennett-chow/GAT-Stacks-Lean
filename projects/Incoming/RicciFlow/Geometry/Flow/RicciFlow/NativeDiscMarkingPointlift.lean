/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointregular
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Open comparison lift on the actual complex points -/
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

/-- The full incidence relation is closed, and the lift on the
isomorphism open is injective with continuous inverse onto that open. -/
def nativeDiscPointLift {M X : Scheme.{0}} (p : M ⟶ X)
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M)) (r : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    {Ω : TopologicalSpace.Opens Y} (j : Ω → V) : Prop :=
  IsClosed {z : V × Y | r z.1 = a z.2 ≫ p} ∧ Function.Injective j ∧ IsOpenMap j

/-- No metric comparison or continuity of the lift is assumed.
Use regular section values and compactness of the resolving model. -/
def nativeDiscMarkingPointliftContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜)
    [IsClosedImmersion i] {β : Type*} (v : β → A) (_hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
      {Y V : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace V]
      (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M)) (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)),
      let m := fun y => a y (IsLocalRing.closedPoint ℂ)
      let Ω := nativeDiscPointDomain p m
      ∀ (j : Ω → V), Function.Injective a → Function.Injective r →
      (∀ y, a y ≫ p ≫ s = 𝟙 _) → (∀ z, r z ≫ s = 𝟙 _) →
      (∀ f : Spec (CommRingCat.of ℂ) ⟶ M, f ≫ p ≫ s = 𝟙 _ → ∃ y, a y = f) →
      (∀ x, r (j x) = a x.val ≫ p) →
      nativeDiscLocalValues m (fun y => nativeDiscPointEvaluation (a y)) →
      nativeDiscLocalValues (fun z => r z (IsLocalRing.closedPoint ℂ))
        (fun z => nativeDiscPointEvaluation (r z)) →
      nativeDiscPointLift p a r j

private lemma lift_common {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (had : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤) (x y : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U := by
  have h := (native_disc_proj_cover 𝒜 v hv had).1
  obtain ⟨b, hb⟩ := h (i x)
  obtain ⟨d, hd⟩ := h (i y)
  suffices ∃ f : A, f ∈ 𝒜 1 ∧ i x ∈ Proj.basicOpen 𝒜 f ∧ i y ∈ Proj.basicOpen 𝒜 f by
    obtain ⟨f, hf, hx, hy⟩ := this
    exact ⟨i ⁻¹ᵁ Proj.basicOpen 𝒜 f, (Proj.isAffineOpen_basicOpen 𝒜 f hf Nat.one_pos).preimage i,
      hx, hy⟩
  by_cases hy : i y ∈ Proj.basicOpen 𝒜 (v b)
  · exact ⟨v b, hv b, hb, hy⟩
  by_cases hx : i x ∈ Proj.basicOpen 𝒜 (v d)
  · exact ⟨v d, hv d, hx, hd⟩
  refine ⟨v b + v d, add_mem (hv b) (hv d), ?_, ?_⟩
  · rw [Proj.mem_basicOpen] at hx hb ⊢
    intro hh
    have h₁ : v b + v d ∈ (i x).asHomogeneousIdeal.toIdeal := hh
    have h₂ : v d ∈ (i x).asHomogeneousIdeal.toIdeal := not_not.mp hx
    exact hb (by simpa using sub_mem h₁ h₂)
  · rw [Proj.mem_basicOpen] at hy hd ⊢
    intro hh
    have h₁ : v b + v d ∈ (i y).asHomogeneousIdeal.toIdeal := hh
    have h₂ : v b ∈ (i y).asHomogeneousIdeal.toIdeal := not_not.mp hy
    exact hd (by simpa using sub_mem h₁ h₂)

variable {M X : Scheme.{0}} {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]

private lemma lift_transition (p : M ⟶ X) (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    (ha : nativeDiscLocalValues (fun y => a y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (a y))) :
    nativeDiscLocalValues (fun y => (a y ≫ p) (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (a y ≫ p)) := by
  refine ⟨p.continuous.comp ha.1, ?_⟩
  intro U y hy
  obtain ⟨E, hc, he⟩ := ha.2 (p ⁻¹ᵁ U) y hy
  refine ⟨fun z => (E z).comp (p.app U).hom, fun b => hc (p.app U b), ?_⟩
  intro z hz b
  let x := a z (IsLocalRing.closedPoint ℂ)
  change E z (p.app U b) = _
  rw [he z hz, ← p.germ_stalkMap_apply U x hz b]
  exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a z) p) _).symm

private lemma lift_closed (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (hu : ∀ x y : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U)
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (b : Y → (Spec (CommRingCat.of ℂ) ⟶ X))
    (hr : ∀ v, r v ≫ s = 𝟙 _) (hb : ∀ y, b y ≫ s = 𝟙 _)
    (hr' : nativeDiscLocalValues (fun v => r v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (r v)))
    (hb' : nativeDiscLocalValues (fun y => b y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (b y))) :
    IsClosed {z : V × Y | r z.1 = b z.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨v, y⟩ hne
  let x := r v (IsLocalRing.closedPoint ℂ)
  let z := b y (IsLocalRing.closedPoint ℂ)
  have hxz : x ≠ z := by
    intro he
    have h := (pointEquivClosedPoint s).injective
      (a₁ := ⟨r v, hr v⟩) (a₂ := ⟨b y, hb y⟩) (Subtype.ext he)
    exact hne (congrArg Subtype.val h)
  have hcl : IsClosed {z} := (pointEquivClosedPoint s ⟨b y, hb y⟩).property
  obtain ⟨U, hU, hx, hz⟩ := hu x z
  let O : X.Opens := ⟨{z}ᶜ, hcl.isOpen_compl⟩
  obtain ⟨t, ht, htx⟩ := hU.exists_basicOpen_le (⟨x, hxz⟩ : O) hx
  obtain ⟨F, hF, heF⟩ := hr'.2 U v hx
  obtain ⟨G, hG, heG⟩ := hb'.2 U y hz
  have hunit (f : Spec (CommRingCat.of ℂ) ⟶ X) (hf : f (IsLocalRing.closedPoint ℂ) ∈ U) :
      nativeDiscPointEvaluation f (X.presheaf.germ U _ hf t) ≠ 0 ↔
        f (IsLocalRing.closedPoint ℂ) ∈ X.basicOpen t := by
    have : IsLocalHom (nativeDiscPointEvaluation f) := Scheme.isLocalHom_stalkClosedPointTo' f
    rw [X.mem_basicOpen _ _ hf, ← isUnit_map_iff (nativeDiscPointEvaluation f),
      isUnit_iff_ne_zero]
  have hdiff : F v t ≠ G y t := by
    rw [heF v hx, heG y hz]
    intro he
    have h := (hunit (r v) hx).mpr htx
    rw [he] at h
    exact ht ((hunit (b y) hz).mp h) rfl
  have h₁ := (hF t).comp (continuous_fst.continuousAt (x := (v, y)))
  have h₂ := (hG t).comp (continuous_snd.continuousAt (x := (v, y)))
  have h₃ := (hr'.1.comp continuous_fst).continuousAt (x := (v, y))
  have h₄ := (hb'.1.comp continuous_snd).continuousAt (x := (v, y))
  have hdiff' := (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr hdiff)
  filter_upwards [hdiff', h₃ (U.isOpen.mem_nhds hx),
    h₄ (U.isOpen.mem_nhds hz)] with u h h₅ h₆
  intro hu'
  apply sub_ne_zero.mp h
  change F u.1 t = G u.2 t
  rw [heF u.1 h₅, heG u.2 h₆]
  have eq (f g : Spec (CommRingCat.of ℂ) ⟶ X) (h : f = g)
      (hf : f (IsLocalRing.closedPoint ℂ) ∈ U) (hg : g (IsLocalRing.closedPoint ℂ) ∈ U) :
      nativeDiscPointEvaluation f (X.presheaf.germ U _ hf t) =
        nativeDiscPointEvaluation g (X.presheaf.germ U _ hg t) := by subst g; rfl
  exact eq _ _ hu' _ _

/-- A compact projection excludes all other inverse images at once.
The scheme isomorphism locus determines the open before any metric comparison. -/
theorem native_disc_marking_pointlift : nativeDiscMarkingPointliftContract := by
  intro σ A _ _ _ 𝒜 _ M X p i _ β v hv had s _ Y V _ _ _ a r m Ω j ha hr hsa hsr hc hj h₀ h₁
  have hclosed := lift_closed s (lift_common 𝒜 i v hv had) r (fun y => a y ≫ p)
    hsr (fun y => by rw [Category.assoc]; exact hsa y) h₁ (lift_transition p a h₀)
  obtain ⟨D, hD, huniq⟩ := native_disc_marking_liftpoint p ⊤
  have hd (x : Ω) : r (j x) (IsLocalRing.closedPoint ℂ) ∈ D := by
    rw [hj]
    apply (hD (m x.val)).mpr
    exact ⟨trivial, interior_subset
      (s := {y | ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)}) x.property⟩
  have hi (x : Ω) (y : Y) (h : r (j x) = a y ≫ p) : x.val = y :=
    ha ((huniq _ (hd x)).unique (hj x).symm h.symm)
  refine ⟨hclosed, fun x y h => Subtype.ext (hi x y.val (by rw [h, hj])), ?_⟩
  intro U hu
  let W := (Subtype.val : Ω → Y) '' U
  have hw : IsOpen W := Ω.isOpen.isOpenMap_subtype_val U hu
  let S := {z : V × Y | r z.1 = a z.2 ≫ p} ∩ Prod.snd ⁻¹' Wᶜ
  have hS : IsClosed (Prod.fst '' S) :=
    isClosedMap_fst_of_compactSpace _ (hclosed.inter (hw.isClosed_compl.preimage continuous_snd))
  let L := fun z => r z (IsLocalRing.closedPoint ℂ)
  have he : j '' U = (L ⁻¹' (D : Set X)) ∩ (Prod.fst '' S)ᶜ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hd x, ?_⟩
      rintro ⟨⟨z, y⟩, ⟨he, hny⟩, hz⟩
      change z = j x at hz
      subst z
      exact hny ⟨x, hx, hi x y he⟩
    rintro ⟨hz, hbad⟩
    obtain ⟨f, hf, -⟩ := huniq (r z) hz
    obtain ⟨y, rfl⟩ := hc f (by rw [← Category.assoc, hf, hsr])
    have hy : y ∈ W := by
      by_contra h
      exact hbad ⟨(z, y), ⟨hf.symm, h⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, hr ((hj x).trans hf)⟩
  rw [he]
  exact (D.isOpen.preimage h₁.1).inter hS.isOpen_compl

end DifferentialGeometry.PDE.RicciFlow
end
