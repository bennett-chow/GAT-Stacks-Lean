/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdet

/-! # A projective birational morphism onto a normal curve -/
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

/-- One rational tuple describes the inverse on all affine primes. -/
def nativeDiscPointCurveRow {M X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X)
    {ι : Type*} (x : ι → X.functionField) : Prop :=
  (∃ k, x k = 1) ∧
    ∀ (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] (t : U),
      letI : Nonempty U := ⟨t⟩
      nativeDiscInverseGerm Γ(X, U) x (hU.primeIdealOf t).asIdeal ↔
        ∃ O : X.Opens, t.val ∈ O ∧ IsIso (p ∣_ O)

/-- From a single parameter at each closed point upstairs and normality
downstairs, the inverse extends at every prime of the original target. -/
def nativeDiscMarkingPointcurveContract : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s] [LocallyOfFiniteType (p ≫ s)]
    (O : X.Opens), Nonempty O → IsIso (p ∣_ O) →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ {Y : Type*} (m : Y → M), (∀ t : M, IsClosed {t} → t ∈ Set.range m) →
    nativeDiscPointDimension m 1 →
    ∀ {ι : Type*} [Fintype ι] (x : ι → X.functionField), nativeDiscPointCurveRow p x →
    IsIso p

open private source_affine_normal source_affine_dimension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointnormal

private lemma curve_inverse {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra ℂ A]
    {ι : Type*} [Finite ι] (x : ι → K) (hx : ∃ k, x k = 1)
    (hd : Algebra.trdeg ℂ A ≤ ↑(1 : ℕ)) (q : Ideal A) (hq : q.IsPrime) :
    nativeDiscInverseGerm A x q := by
  obtain ⟨_, _, _, -, -, hentry, hinv⟩ := native_disc_local_ratios A x hx
  by_contra hn
  have hle : nativeDiscEntryIdeal A x ≤ q := by
    apply (hentry q).mpr
    intro k j
    by_contra hj
    exact hn ((hinv q hq).mpr ⟨k, j, hj⟩)
  obtain ⟨P, hp, hlt, hsub, ⟨g, hg, hg'⟩, ⟨d, hd', hn'⟩⟩ :=
    native_disc_row_ideal A x hx q hq hle
  have hi := native_disc_row_lift A P q hp hlt.le d g (hle hd') hn' (hsub hg) hg' 0
    Fin.elim0 algebraicIndependent_empty_type
  have hh := hi.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hd)
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin,
    Cardinal.lift_natCast, Nat.cast_le] at hh
  omega

/-- Apply the one-dimensional bound in each affine coordinate ring.
Every scheme prime lies on the inverse locus, so the map itself is an isomorphism. -/
theorem native_disc_marking_pointcurve : nativeDiscMarkingPointcurveContract := by
  intro M X _ _ p s _ _ O hO hi hn Y m hm hdim ι _ x hx
  have hd := native_disc_marking_pointdimension p s O hO hi m 1 hm hdim
  have := LocallyOfFiniteType.isLocallyNoetherian s
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro y
  obtain ⟨_, ⟨V, hv, rfl⟩, hy, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  let t : V := ⟨y, hy⟩
  have : Nonempty V := ⟨t⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hv⟩
  have := source_affine_normal X hn V hv
  have := functionField_isFractionRing_of_isAffineOpen X V hv
  obtain ⟨_, -, hd'⟩ := source_affine_dimension X (nativeDiscPointScalars s) V 1 hd
  exact (hx.2 V hv t).mp (curve_inverse x hx.1 hd' _ (hv.primeIdealOf t).isPrime)

end DifferentialGeometry.PDE.RicciFlow
end
