/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbirational
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The polynomial embeddings over the given complex base -/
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

/-- Constant coefficients with codomain the degree zero subring of the polynomial grading. -/
def nativeDiscPointConstants (n : ℕ) : ℂ →+* ↥(gradeℂ n 0) where
  toFun z := ⟨MvPolynomial.C z, by apply MvPolynomial.isHomogeneous_C⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)

local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

/-- Use the actual coordinate generators and the same structure morphism in both bases. -/
def nativeDiscMarkingPointgradingContract : Prop :=
  ∀ n : ℕ,
    let 𝒢 := gradeℂ n
    let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    (∀ i, x i ∈ 𝒢 1) ∧ Algebra.adjoin (𝒢 0) (Set.range x) = ⊤ ∧
    Function.Bijective (nativeDiscPointConstants n) ∧
    IsIso (Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n))) ∧ IsProper (baseℂ n) ∧
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
      (j : M ⟶ Proj 𝒢) [IsClosedImmersion j] (p : M ⟶ X)
      (s : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s], j ≫ baseℂ n = p ≫ s →
      IsProper (p ≫ s) ∧ IsProper p ∧
      (∃ b : X ⟶ Spec (CommRingCat.of (𝒢 0)), IsSeparated b ∧
        b ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)) = s ∧
        p ≫ b = j ≫ Proj.toSpecZero 𝒢) ∧
      ∃ k : M ⟶ pullback (baseℂ n) s, IsClosedImmersion k ∧
        k ≫ pullback.fst (baseℂ n) s = j ∧ k ≫ pullback.snd (baseℂ n) s = p

/-- Polynomial projective coordinates generate in degree one over the constants.
Cancel the base isomorphism only after identifying the very same complex map. -/
theorem native_disc_marking_pointgrading :
    nativeDiscMarkingPointgradingContract := by
  classical
  intro n 𝒢 x
  have hgen : Algebra.adjoin (𝒢 0) (Set.range x) = ⊤ := by
    let S := Algebra.adjoin (𝒢 0) (Set.range x)
    refine top_unique fun p hp => ?_
    clear hp
    induction p using MvPolynomial.induction_on with
    | C z => exact S.algebraMap_mem (nativeDiscPointConstants n z)
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  have hbij : Function.Bijective (nativeDiscPointConstants n) := by
    constructor
    · intro a b hab
      exact MvPolynomial.C_injective (Fin (n + 1)) ℂ (congrArg Subtype.val hab)
    · intro z
      have hz : z.val.totalDegree = 0 :=
        (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr z.property
      exact ⟨z.val.coeff 0, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz).symm⟩
  let e := Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n))
  have he : IsIso e := isIso_SpecMap_iff.mpr hbij
  have : Algebra.FiniteType (𝒢 0) (MvPolynomial (Fin (n + 1)) ℂ) := by
    refine ⟨(Set.finite_range x).toFinset, ?_⟩
    rwa [Set.Finite.coe_toFinset]
  have hp : IsProper (Proj.toSpecZero 𝒢 ≫ e) := by infer_instance
  refine ⟨MvPolynomial.isHomogeneous_X ℂ, hgen, hbij, he, hp, ?_⟩
  intro M X _ _ j _ p s _ hj
  have hps : IsProper (p ≫ s) := by
    rw [← hj]
    exact inferInstanceAs (IsProper (j ≫ Proj.toSpecZero 𝒢 ≫ e))
  refine ⟨hps, IsProper.of_comp p s, ?_,
    (native_disc_marking_pointbirational p).2.2.2 _ s j hj.symm⟩
  refine ⟨s ≫ inv e, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · apply (cancel_mono e).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc]
    exact hj.symm

end DifferentialGeometry.PDE.RicciFlow
end
