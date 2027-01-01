/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Resolution dimensions from the source and normal crossings -/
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

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Algebraic parameters at each complex point before choosing any analytic atlas. -/
def nativeDiscPointDivisorParameters {M : Scheme.{0}} (s : M ⟶ Sℂ)
    {δ : Type*} (z : δ → M) (n : ℕ) : Prop :=
  let m := fun y : ptsℂ s => y.val (IsLocalRing.closedPoint ℂ)
  ∀ p : ptsℂ s, ∃ (t : Fin n → M.presheaf.stalk (m p)) (k : δ → Fin n),
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
    Set.InjOn k {i | z i ⤳ m p} ∧
    (∀ i, ∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
      (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {t (k i)})

/-- Recover the two function field dimensions and resolution regularity before
forming charts, using the source dimension and the stated exceptional complement. -/
def nativeDiscMarkingPointstalksContract : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : M ⟶ Sℂ) (r : X ⟶ Sℂ) [LocallyOfFiniteType s] [LocallyOfFiniteType r],
    p ≫ r = s → ∀ {δ : Type*} (z : δ → M) (D : δ → M.Opens) (n : ℕ),
    Order.krullDim X = n →
    (∀ i, Order.coheight (z i) = 1 ∧ (D i : Set M) = (closure {z i})ᶜ) →
    (∀ x : M, (∀ i, x ∈ D i) ↔ ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O)) →
    nativeDiscPointDivisorParameters s z n →
    nativeDiscPointHeight s n ∧ nativeDiscPointHeight r n ∧
    ∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)

open private canonical_pullback from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield

private lemma finite_height {M : Scheme.{0}} [IsIntegral M]
    (s : M ⟶ Sℂ) [LocallyOfFiniteType s] {δ : Type*} {z : δ → M} {n : ℕ}
    (h : nativeDiscPointDivisorParameters s z n) : ∃ k, nativeDiscPointHeight s k := by
  let m := fun y : ptsℂ s => y.val (IsLocalRing.closedPoint ℂ)
  have hm (x : M) (hx : IsClosed {x}) : x ∈ Set.range m := by
    obtain ⟨y, hy⟩ := (pointEquivClosedPoint s).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have ht : nativeDiscPointDimension m n := by
    intro y
    obtain ⟨t, _, he, _⟩ := h y
    exact ⟨t, he⟩
  have hU : Nonempty (⊤ : M.Opens) := ⟨⟨genericPoint M, by simp⟩⟩
  have : LocallyOfFiniteType (𝟙 M ≫ s) := by rw [Category.id_comp]; infer_instance
  have hb := native_disc_marking_pointdimension (𝟙 M) s ⊤ hU (by infer_instance) m n hm ht
  exact ⟨_, (Cardinal.cast_toNat_of_lt_aleph0
    (lt_of_le_of_lt hb Cardinal.natCast_lt_aleph0)).symm⟩

private lemma height_dimension {X : Scheme.{0}} [IsIntegral X]
    (r : X ⟶ Sℂ) [LocallyOfFiniteType r] (k : ℕ) (hk : nativeDiscPointHeight r k) :
    Order.krullDim X = k := by
  have := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨h, _⟩ := native_disc_marking_pointheight r k hk
  have hc (x : X) (hx : IsClosed {x}) : (Order.coheight x : WithBot ℕ∞) = k :=
    (ringKrullDim_stalk_eq_coheight x).symm.trans (h x hx)
  apply le_antisymm
  · rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro x
    obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints
      ((Set.singleton_nonempty x).mono subset_closure) isClosed_closure.isLocallyClosed
    have hyx : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
    exact (WithBot.coe_le_coe.mpr (Order.coheight_anti hyx)).trans_eq (hc y hy')
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isOpen_univ.isLocallyClosed
  exact (hc x hx).symm.trans_le (Order.coheight_le_krullDim x)

private lemma parameter_regular {M : Scheme.{0}} [IsIntegral M]
    (s : M ⟶ Sℂ) [LocallyOfFiniteType s] {δ : Type*} {z : δ → M} {n : ℕ}
    (hn : nativeDiscPointHeight s n) (h : nativeDiscPointDivisorParameters s z n)
    (x : M) (hx : IsClosed {x}) : IsRegularLocalRing (M.presheaf.stalk x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨y, hy⟩ := (pointEquivClosedPoint s).surjective ⟨x, hx⟩
  have he : y.val (IsLocalRing.closedPoint ℂ) = x := congrArg Subtype.val hy
  subst x
  obtain ⟨t, _, ht, _⟩ := h y
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [(native_disc_marking_pointheight s n hn).1 _ hx, ht]
  have hle : (Ideal.span (Set.range t)).spanFinrank ≤ n := by
    rw [Ideal.span]
    apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range t))
    rw [← Set.image_univ]
    simpa using Set.ncard_image_le (f := t) (Set.finite_univ (α := Fin n))
  exact_mod_cast hle

/-- The actual isomorphism open meets the generic point. Compute its common
function-field dimension using closed source stalks, then apply the same parameter
bound on the resolution before the analytic chart construction. -/
theorem native_disc_marking_pointstalks : nativeDiscMarkingPointstalksContract := by
  intro M X _ _ p s r _ _ hs δ z D n hd hz hD ht
  have hg (i : δ) : genericPoint M ∈ D i := by
    change genericPoint M ∈ (D i : Set M)
    rw [(hz i).2, Set.mem_compl_iff, ← specializes_iff_mem_closure]
    intro hi
    have hmax : IsMax (z i) := fun y _ =>
      Scheme.le_iff_specializes.mpr (hi.trans (genericPoint_specializes y))
    exact one_ne_zero ((hz i).1.symm.trans (Order.coheight_eq_zero.mpr hmax))
  obtain ⟨O, hO, hi⟩ := (hD _).mp hg
  obtain ⟨e, he⟩ := canonical_pullback p O ⟨⟨_, hO⟩⟩ hi
  obtain ⟨k, hk⟩ := finite_height s ht
  have hx := (native_disc_marking_pointheight s k hk).2 p r hs e he
  have heq : k = n := by exact_mod_cast (height_dimension r k hx).symm.trans hd
  subst k
  exact ⟨hk, hx, parameter_regular s hk ht⟩

end DifferentialGeometry.PDE.RicciFlow
end
