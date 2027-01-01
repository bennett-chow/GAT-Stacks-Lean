/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdense
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermFaithful
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Connectedness through the dense regular lift -/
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

/-- The regular comparison has dense connected source and image.
Its image is precisely the isomorphism locus in the regular carrier. -/
def nativeDiscPointReach {M X : Scheme.{0}} (p : M ⟶ X)
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    (m : Y → M) (z : V → X) (j : nativeDiscPointDomain p m → V) : Prop :=
  let Ω := nativeDiscPointDomain p m
  Dense (Ω : Set Y) ∧ ConnectedSpace Ω ∧ DenseRange j ∧ ConnectedSpace V ∧
    ∀ v, v ∈ Set.range j ↔ ∃ O : X.Opens, z v ∈ O ∧ IsIso (p ∣_ O)

/-- Propagate connectedness of the resolving model by a dense continuous
lift, using only the original regular sections and point maps. -/
def nativeDiscMarkingPointreachContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [ConnectedSpace Y]
    [TopologicalSpace V] (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)),
    let m := fun y => a y (IsLocalRing.closedPoint ℂ)
    let z := fun v => r v (IsLocalRing.closedPoint ℂ)
    let Ω := nativeDiscPointDomain p m
    Nonempty Ω → nativeDiscPointSections F m (fun y => nativeDiscPointEvaluation (a y)) →
    (∀ f : Spec (CommRingCat.of ℂ) ⟶ M, f ≫ p ≫ s = 𝟙 _ → ∃ y, a y = f) →
    Function.Injective r → (∀ y, r y ≫ s = 𝟙 _) → nativeDiscPointDense z →
    ∀ j : Ω → V, Continuous j → (∀ x, r (j x) = a x.val ≫ p) →
      nativeDiscPointReach p m z j

private lemma reach_open {M : Scheme.{0}}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [ConnectedSpace Y]
    (W : M.Opens) (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (hs : nativeDiscPointSections F m ε) (hne : (m ⁻¹' (W : Set M)).Nonempty) :
    Dense (m ⁻¹' (W : Set M)) ∧ IsPreconnected (m ⁻¹' (W : Set M)) := by
  classical
  apply native_disc_open_connected (F := F) _ hne
  intro p
  obtain ⟨_, ⟨U, hu, rfl⟩, hp, -⟩ := M.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (m p)) isOpen_univ
  let c := chartAt F p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y := IsManifold.chart_mem_maximalAtlas p
  have hcp : p ∈ c.source := mem_chart_source _ _
  let S := c.target ∩ c.symm ⁻¹' (m ⁻¹' (U : Set M))
  have ho : IsOpen S := c.symm.isOpen_inter_preimage (U.isOpen.preimage hs.1.1)
  have hx : c p ∈ S :=
    ⟨c.map_source hcp, show m (c.symm (c p)) ∈ U by rwa [c.left_inv hcp]⟩
  refine ⟨c, S, hcp, ho, inter_subset_left, hx, ?_⟩
  intro z hz hz'
  obtain ⟨b, hb, hbz⟩ := hu.exists_basicOpen_le (⟨m (c.symm z), hz'⟩ : W) hz.2
  let f := fun y => if hy : m y ∈ U then ε y (M.presheaf.germ U (m y) hy b) else 0
  have hiff (y : Y) (hy : m y ∈ U) : f y ≠ 0 ↔ m y ∈ M.basicOpen b := by
    unfold f
    rw [dite_eq_left hy, ← isUnit_iff_ne_zero, isUnit_map_iff, M.mem_basicOpen _ _ hy]
  refine ⟨f ∘ c.symm, (hiff _ hz.2).mpr hbz, ?_⟩
  intro w hw
  refine ⟨?_, fun h => hb ((hiff _ hw.2).mp h)⟩
  have hd : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f (c.symm w) := by
    apply hs.2 U _ hw.2 b
    filter_upwards with y hy
    exact dite_eq_left hy
  exact (contMDiffAt_iff_contDiffAt.mp
    (hd.comp w (contMDiffAt_symm_of_mem_maximalAtlas hc hw.1))).differentiableAt (by simp)

/-- The exceptional complement is connected by the principal-section
test. The lift reaches exactly the regular points on the isomorphism open,
so the preceding density theorem applies without assuming connectedness below. -/
theorem native_disc_marking_pointreach : nativeDiscMarkingPointreachContract := by
  intro M X p s E _ _ Y V _ _ _ _ _ a r m z Ω hne hs hcov hinj hr hd j hj hmap
  obtain ⟨D, hD, huniq⟩ := native_disc_marking_liftpoint p ⊤
  have hD' (x : M) : p x ∈ D ↔ ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O) :=
    (hD x).trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have hΩ : (Ω : Set Y) = m ⁻¹' ((p ⁻¹ᵁ D) : Set M) := by
    have he : {y | ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)} =
        m ⁻¹' ((p ⁻¹ᵁ D) : Set M) := Set.ext fun y => (hD' (m y)).symm
    change interior _ = _
    rw [he, ((p ⁻¹ᵁ D).isOpen.preimage hs.1.1).interior_eq]
  have ho (y : Y) : y ∈ Ω ↔ p (m y) ∈ D := Set.ext_iff.mp hΩ y
  obtain ⟨x⟩ := hne
  have h₀ : Nonempty D := ⟨⟨_, (ho x.val).mp x.property⟩⟩
  have : ∀ y, IsLocalHom (nativeDiscPointEvaluation (a y)) :=
    fun y => Scheme.isLocalHom_stalkClosedPointTo' _
  have H := reach_open (p ⁻¹ᵁ D) m _ hs ⟨x.val, (ho _).mp x.property⟩
  rw [← hΩ] at H
  have hcon : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp ⟨⟨_, x.property⟩, H.2⟩
  have he (v : V) : v ∈ Set.range j ↔ z v ∈ D := by
    constructor
    · rintro ⟨y, rfl⟩
      unfold z
      rw [hmap]
      exact (ho y.val).mp y.property
    intro hv
    obtain ⟨f, hf, -⟩ := huniq (r v) hv
    obtain ⟨y, rfl⟩ := hcov f (by rw [← Category.assoc, hf, hr])
    have hy : y ∈ Ω := (ho y).mpr (show (a y ≫ p) (IsLocalRing.closedPoint ℂ) ∈ D by
      rw [hf]; exact hv)
    exact ⟨⟨y, hy⟩, hinj ((hmap _).trans hf)⟩
  have hjd : DenseRange j := (hd D h₀).mono fun v hv => (he v).mpr hv
  have : PreconnectedSpace V := hjd.preconnectedSpace hj
  have hc : ConnectedSpace V := ⟨⟨j x⟩⟩
  refine ⟨H.1, hcon, hjd, hc, ?_⟩
  intro v
  constructor
  · rintro ⟨y, rfl⟩
    unfold z
    rw [hmap]
    exact (hD' _).mp ((ho y.val).mp y.property)
  rintro ⟨O, hv, hi⟩
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (p ∣_ O).base).surjective
    (⟨z v, hv⟩ : O)
  have hy' : p y.val = z v := by
    change ((p ⁻¹ᵁ O).ι ≫ p) y = _
    rw [← morphismRestrict_ι]
    exact congrArg Subtype.val hy
  apply (he v).mpr
  rw [← hy']
  exact (hD' _).mpr ⟨O, y.property, hi⟩

end DifferentialGeometry.PDE.RicciFlow
end
