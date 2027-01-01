/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocusinput
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # A common local determinant for function field and point derivations -/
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

/-- For the actual stalk, a single change of differentials computes determinants
over every coefficient map. It is chosen before the map and the derivations. -/
def nativeDiscPointCotangent {M : Scheme.{0}} (s : M ⟶ Sℂ) : Prop :=
  ∀ y : ptsℂ s,
    let x := y.val (IsLocalRing.closedPoint ℂ)
    let R := M.presheaf.stalk x
    let c := (M.presheaf.germ ⊤ x (by simp)).hom.comp (nativeDiscPointScalars s)
    letI := c.toAlgebra
    ∀ (n : ℕ) (t : Fin n → R),
      IsLocalRing.maximalIdeal R = Ideal.span (Set.range t) →
      ∀ u : Fin n → R, ∃ A : Matrix (Fin n) (Fin n) R,
        (∀ i, KaehlerDifferential.D ℂ R (u i) =
          ∑ j, A i j • KaehlerDifferential.D ℂ R (t j)) ∧
        ∀ {K : Type} [CommRing K] (g : R →+* K) (f : Fin n → R → K),
          (∀ j a b, f j (a + b) = f j a + f j b) →
          (∀ j a b, f j (a * b) = g a * f j b + g b * f j a) →
          (∀ j z, f j (c z) = 0) →
          (Matrix.of fun i j => f j (u i)).det = g A.det * (Matrix.of fun i j => f j (t i)).det

/-- Apply the local differential comparison at every original over-base point. -/
def nativeDiscMarkingPointcotangentContract : Prop :=
  ∀ {M : Scheme.{0}} (s : M ⟶ Sℂ) [LocallyOfFiniteType s], nativeDiscPointCotangent s

open IsLocalRing KaehlerDifferential
open private eval_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointevaluation

private lemma finite_local {M : Scheme.{0}} (s : M ⟶ Sℂ) [LocallyOfFiniteType s] (x : M) :
    ((M.presheaf.germ ⊤ x (by simp)).hom.comp (nativeDiscPointScalars s)).EssFiniteType := by
  let R := CommRingCat.of ℂ
  let u := ((Spec R).presheaf.germ ⊤ (s x) trivial).hom.comp (Scheme.ΓSpecIso R).inv.hom
  have h : (M.presheaf.germ ⊤ x (by simp)).hom.comp (nativeDiscPointScalars s) =
      (s.stalkMap x).hom.comp u := by
    apply RingHom.ext
    intro z
    exact (s.germ_stalkMap_apply ⊤ x trivial ((Scheme.ΓSpecIso R).inv z)).symm
  have hu : Function.Surjective u := by
    have he : s x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    unfold u
    rw [he]
    intro y
    refine ⟨(stalkClosedPointIso R).hom y, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).hom).injective
    change ((Spec R).presheaf.germ ⊤ (IsLocalRing.closedPoint ℂ) trivial ≫
      (stalkClosedPointIso R).hom) ((Scheme.ΓSpecIso R).inv _) = _
    rw [germ_stalkClosedPointIso_hom]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id _
  rw [h]
  exact (RingHom.FiniteType.of_surjective u hu).essFiniteType.comp
    (LocallyOfFiniteType.stalkMap s x)

section Local

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}

private lemma span_parameters [IsLocalRing R] [Algebra.EssFiniteType ℂ R]
    (ε : R →+* ℂ) [IsLocalHom ε] (hε : ∀ z, ε (algebraMap ℂ R z) = z)
    (t : Fin n → R) (ht : maximalIdeal R = Ideal.span (Set.range t)) :
    Submodule.span R (Set.range fun i => D ℂ R (t i)) = ⊤ := by
  let N := Submodule.span R (Set.range fun i => D ℂ R (t i))
  let W := (⊤ : Submodule R (KaehlerDifferential ℂ R))
  apply eq_top_iff.mpr
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  let P := N ⊔ maximalIdeal R • W
  have ht' (i) : t i ∈ maximalIdeal R := by
    rw [ht]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hi (a : R) (ha : a ∈ maximalIdeal R) : D ℂ R a ∈ P := by
    rw [ht, Ideal.span] at ha
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ha
    rw [_root_.map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [smul_eq_mul, Derivation.leibniz]
    exact Submodule.add_mem_sup (N.smul_mem (c i) (Submodule.subset_span (Set.mem_range_self i)))
      (Submodule.smul_mem_smul (ht' i) (Submodule.mem_top))
  change W ≤ P
  unfold W
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have ha : a - algebraMap ℂ R (ε a) ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff ε, map_sub, hε, sub_self]
    exact not_isUnit_zero
  have hx := hi _ ha
  rwa [map_sub, Derivation.map_algebraMap, sub_zero] at hx

end Local

private lemma deriv_value {R K : Type} [CommRing R] [Algebra ℂ R] [CommRing K]
    (g : R →+* K) (f : R → K) (ha : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ x y, f (x * y) = g x * f y + g y * f x)
    (hc : ∀ z, f (algebraMap ℂ R z) = 0)
    {n : ℕ} (t : Fin n → R) (u : R) (a : Fin n → R)
    (h : D ℂ R u = ∑ i, a i • D ℂ R (t i)) :
    f u = ∑ i, g (a i) * f (t i) := by
  let := g.toAlgebra
  let := (g.comp (algebraMap ℂ R)).toAlgebra
  have : IsScalarTower ℂ R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let d : Derivation ℂ R K := {
    toFun := f
    map_add' := ha
    map_smul' := fun z x => by
      change f (z • x) = z • f x
      rw [Algebra.smul_def, hm, hc, mul_zero, add_zero]
      rfl
    map_one_eq_zero' := by
      change f 1 = 0
      simpa using hc 1
    leibniz' := hm }
  have e := congrArg d.liftKaehlerDifferential h
  simp only [Derivation.liftKaehlerDifferential_comp_D, _root_.map_sum, map_smul] at e
  exact e

/-- Use one change of generators before choosing any target ring or test. -/
theorem native_disc_marking_pointcotangent : nativeDiscMarkingPointcotangentContract := by
  intro M s _ y x R c
  let := c.toAlgebra
  have : Algebra.EssFiniteType ℂ R := finite_local s x
  let ε := nativeDiscPointEvaluation y.val
  have : IsLocalHom ε := Scheme.isLocalHom_stalkClosedPointTo' y.val
  have he (z) : ε (algebraMap ℂ R z) = z := eval_scalar s y.val y.property z
  intro n t ht u
  have hs := span_parameters ε he t ht
  have h (i : Fin n) : D ℂ R (u i) ∈ Submodule.span R (Set.range fun j => D ℂ R (t j)) := by
    rw [hs]
    exact Submodule.mem_top
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (h i)
  let A := Matrix.of a
  refine ⟨A, fun i => (ha i).symm, ?_⟩
  intro K _ g f hadd hmul hc
  have e : (Matrix.of fun i j => f j (u i)) = A.map g * (Matrix.of fun i j => f j (t i)) := by
    ext i j
    rw [Matrix.mul_apply]
    exact deriv_value g (f j) (hadd j) (hmul j) (hc j) t (u i) (a i) (ha i).symm
  rw [e, Matrix.det_mul, RingHom.map_det]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
